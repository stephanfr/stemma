#include "translate.h"

#include <set>

#include <clang/Basic/FileManager.h>
#include <clang/Lex/Lexer.h>
#include <llvm/ADT/StringExtras.h>
#include <llvm/Analysis/CFG.h>
#include <llvm/IR/DebugInfoMetadata.h>
#include <llvm/IR/DebugProgramInstruction.h>
#include <llvm/IR/Dominators.h>
#include <llvm/IR/InstrTypes.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/IntrinsicInst.h>
#include <llvm/IR/Operator.h>

#include "checks.h"

namespace stemma {

namespace ir = core::v0;

namespace {

/// The reader's limits. A function that exceeds them is a gap, so that it does
/// not make the whole package invalid.
constexpr uint64_t blocks_times_locals = 1 << 28;
constexpr unsigned widest = 65536;

constexpr const char *exception = "cpp.exception";

std::string text(const llvm::Value &value) {
  std::string result;
  llvm::raw_string_ostream stream(result);
  value.print(stream);
  return llvm::StringRef(result).trim().split(", !").first.str();
}

ir::Expr variable(const std::string &name) {
  ir::Expr e;
  e.set_op(ir::OP_VAR);
  e.set_name(name);
  return e;
}

ir::Expr boolean(bool value) {
  ir::Expr e;
  e.set_op(value ? ir::OP_TRUE : ir::OP_FALSE);
  return e;
}

ir::Expr bits(const llvm::APInt &value) {
  ir::Expr e;
  e.set_op(ir::OP_BV);
  e.add_index(value.getBitWidth());
  llvm::SmallString<40> digits;
  value.toStringUnsigned(digits);
  e.set_value(digits.str().str());
  return e;
}

ir::Expr bits(unsigned width, uint64_t value) {
  return bits(llvm::APInt(width, value));
}

ir::Expr apply(ir::Op op, std::vector<ir::Expr> args,
               std::vector<uint32_t> index = {}) {
  ir::Expr e;
  e.set_op(op);
  for (ir::Expr &arg : args)
    *e.add_args() = std::move(arg);
  for (const uint32_t i : index)
    e.add_index(i);
  return e;
}

/// The number in a block that does nothing but trap.
std::optional<uint64_t> trap_number(const llvm::BasicBlock &block) {
  const auto *call = llvm::dyn_cast<llvm::IntrinsicInst>(&block.front());
  if (!call || call->getIntrinsicID() != llvm::Intrinsic::ubsantrap ||
      !llvm::isa_and_nonnull<llvm::UnreachableInst>(call->getNextNode()))
    return std::nullopt;
  return llvm::cast<llvm::ConstantInt>(call->getArgOperand(0))->getZExtValue();
}

/// A branch that Clang added: to a trap unless a condition holds.
struct Guard {
  const llvm::Value *condition;
  const llvm::BasicBlock *next;
  uint64_t trap;
};

std::optional<Guard> guard(const llvm::BasicBlock &block) {
  const auto *branch = llvm::dyn_cast<llvm::CondBrInst>(block.getTerminator());
  if (!branch || branch->getSuccessor(0) == branch->getSuccessor(1))
    return std::nullopt;
  const auto trap = trap_number(*branch->getSuccessor(1));
  if (!trap)
    return std::nullopt;
  return Guard{branch->getCondition(), branch->getSuccessor(0), *trap};
}

const llvm::ConstantInt *constant(const llvm::Value *value) {
  return llvm::dyn_cast<llvm::ConstantInt>(value);
}

/// Where control can go, leaving out what a constant condition excludes.
std::vector<const llvm::BasicBlock *>
successors(const llvm::BasicBlock &block) {
  if (const auto found = guard(block)) {
    const llvm::ConstantInt *known = constant(found->condition);
    if (known && known->isZero())
      return {};
    return {found->next};
  }
  if (const auto *branch =
          llvm::dyn_cast<llvm::CondBrInst>(block.getTerminator()))
    if (const llvm::ConstantInt *known = constant(branch->getCondition()))
      return {branch->getSuccessor(known->isZero() ? 1 : 0)};
  return {llvm::succ_begin(&block), llvm::succ_end(&block)};
}

class Translator {
public:
  Translator(const llvm::Function &function, const FunctionInfos &infos,
             SourceMap &sources)
      : function(function), infos(infos), sources(sources),
        dominators(const_cast<llvm::Function &>(function)) {}

  TranslatedFunction run(const FunctionInfo &info) {
    result.info = info;
    ir::Program &program = result.program;
    program.set_instance(info.instance);
    program.set_symbol(info.symbol);
    program.set_view(ir::VIEW_SAFETY);
    if (info.has_open_enum)
      gap("cpp.enum-range",
          "it has a parameter of an enumeration without a fixed underlying "
          "type",
          start());
    if (info.unchecked)
      gap("cpp.unsupported", "it is marked with `no_sanitize`", start());
    if (function.isInterposable())
      gap("cpp.unsupported",
          "it is weak, so the linker may put another function in its place",
          start());
    names();
    signature();
    find_blocks();
    for (const llvm::BasicBlock &block : function)
      if (reachable.contains(&block)) {
        current = program.add_blocks();
        current->set_name(name_of(block));
        for (const llvm::Instruction &i : block)
          if (i.isTerminator())
            ending(i);
          else
            instruction(i);
      }
    if (static_cast<uint64_t>(program.blocks_size()) *
            static_cast<uint64_t>(program.locals_size()) >
        blocks_times_locals)
      gap("cpp.unsupported", "it is too large", start());
    if (!result.gaps.empty()) {
      program.clear_blocks();
      program.clear_locals();
      result.callees.clear();
    }
    return std::move(result);
  }

private:
  // Names

  void names() {
    unsigned counter = 0;
    const auto add = [&](const llvm::Value &value, const char *prefix) {
      std::string name = value.getName().str();
      while (name.empty() || !taken.insert(name).second)
        name = prefix + std::to_string(counter++);
      value_names[&value] = name;
    };
    // Names from the source first, so that made-up ones avoid them.
    for (const bool named : {true, false}) {
      for (const llvm::Argument &a : function.args())
        if (a.hasName() == named)
          add(a, "arg");
      for (const llvm::BasicBlock &b : function) {
        if (b.hasName() == named)
          add(b, "block");
        for (const llvm::Instruction &i : b)
          if (i.hasName() == named && !i.getType()->isVoidTy())
            add(i, "v");
      }
    }
    for (const llvm::BasicBlock &b : function)
      for (const llvm::Instruction &i : b)
        for (const llvm::DbgVariableRecord &record :
             llvm::filterDbgVars(i.getDbgRecordRange()))
          if (record.isDbgDeclare())
            source_names.try_emplace(record.getAddress(),
                                     record.getVariable()->getName().str());
  }

  const std::string &name_of(const llvm::Value &value) const {
    return value_names.at(&value);
  }

  /// A name for something that a value needs beside itself.
  std::string beside(const llvm::Value &value, const char *what) {
    std::string name = name_of(value) + "." + what;
    while (!taken.insert(name).second)
      name += "'";
    return name;
  }

  void declare(const std::string &name, const ir::Type &type,
               const std::string &source_name = "") {
    ir::Variable &local = *result.program.add_locals();
    local.set_name(name);
    *local.mutable_type() = type;
    local.set_source_name(source_name);
  }

  // Source locations

  uint32_t start() {
    if (const llvm::DISubprogram *written = function.getSubprogram())
      return sources.add(written->getFile(), written->getLine(), 0, true);
    return sources.add(result.info.location);
  }

  static const llvm::DILocation *place(const llvm::Instruction &i) {
    const llvm::DILocation *found = i.getDebugLoc().get();
    // Traps are shown as calls of a made-up function that names the problem.
    while (found && found->getInlinedAt())
      found = found->getInlinedAt();
    return found && found->getLine() ? found : nullptr;
  }

  uint32_t source(const llvm::Instruction &i) {
    if (const llvm::DILocation *own = place(i))
      return add(*own, false);
    // The compiler made it up, so it gets the nearest location.
    for (const auto *other = i.getPrevNode(); other;
         other = other->getPrevNode())
      if (const llvm::DILocation *near = place(*other))
        return add(*near, true);
    for (const auto *other = i.getNextNode(); other;
         other = other->getNextNode())
      if (const llvm::DILocation *near = place(*other))
        return add(*near, true);
    return start();
  }

  uint32_t add(const llvm::DILocation &l, bool synthesized) {
    return sources.add(l.getFile(), l.getLine(), l.getColumn(), synthesized);
  }

  // Gaps

  void gap(const std::string &reason, const std::string &explanation,
           uint32_t where) {
    for (const auto &known : result.gaps)
      if (known.reason == reason)
        return;
    result.gaps.push_back({reason, explanation, where});
  }

  void unsupported(const llvm::Instruction &i) {
    gap("cpp.unsupported", "it uses `" + text(i) + "`", source(i));
  }

  // Types

  /// Nothing if the type cannot be translated, with a gap that says why.
  std::optional<ir::Type> type(const llvm::Type &t, const std::string &what,
                               uint32_t where) {
    ir::Type result;
    if (t.isIntegerTy(1)) {
      result.mutable_bool_();
      return result;
    }
    if (t.isIntegerTy() && t.getIntegerBitWidth() <= widest) {
      result.set_bv(t.getIntegerBitWidth());
      return result;
    }
    if (t.isVoidTy()) {
      result.mutable_unit();
      return result;
    }
    if (t.isPointerTy())
      gap("cpp.memory", what + " is a pointer or reference", where);
    else if (t.isFPOrFPVectorTy())
      gap("cpp.floating-point", what + " is a floating-point number", where);
    else
      gap("cpp.class-value", what + " is a class or array", where);
    return std::nullopt;
  }

  /// A parameter or result. Clang marks those that must have a value. An
  /// integer that is not marked carries the bytes of a class.
  std::optional<ir::Type> passed(const llvm::Type &t, bool must_have_value,
                                 const std::string &what, uint32_t where) {
    if (t.isIntegerTy() && !must_have_value) {
      gap("cpp.class-value", what + " is a class passed as an integer", where);
      return std::nullopt;
    }
    return type(t, what, where);
  }

  std::optional<ir::Declaration> declaration(const llvm::Function &f,
                                             const FunctionInfo &about,
                                             const std::string &whose,
                                             uint32_t where) {
    ir::Declaration d;
    bool complete = true;
    for (const llvm::Argument &a : f.args()) {
      const std::string what = whose + "parameter " +
                               (a.hasName() ? "`" + a.getName().str() + "`"
                                            : std::to_string(a.getArgNo() + 1));
      if (const auto t =
              passed(*a.getType(), a.hasAttribute(llvm::Attribute::NoUndef),
                     what, where))
        *d.add_params() = *t;
      else
        complete = false;
    }
    if (const auto t = passed(*f.getReturnType(),
                              f.hasRetAttribute(llvm::Attribute::NoUndef) ||
                                  !about.returns_class,
                              whose + "result", where))
      *d.mutable_returns() = *t;
    else
      complete = false;
    if (f.isVarArg()) {
      gap("cpp.unsupported", whose + "number of parameters varies", where);
      complete = false;
    }
    if (!f.doesNotThrow()) {
      ir::Raise &raise = *d.add_raises();
      raise.set_kind(exception);
      raise.mutable_payload()->mutable_unit();
    }
    return complete ? std::optional(d) : std::nullopt;
  }

  void signature() {
    const auto found = declaration(function, result.info, "", start());
    if (!found)
      return;
    for (const llvm::Argument &a : function.args()) {
      ir::Variable &param = *result.program.add_params();
      param.set_name(name_of(a));
      *param.mutable_type() = found->params(static_cast<int>(a.getArgNo()));
      param.set_source_name(a.getName().str());
    }
    *result.program.mutable_returns() = found->returns();
    *result.program.mutable_raises() = found->raises();
  }

  // Control flow

  /// Finds the blocks that can be reached, and any loop.
  void find_blocks() {
    std::set<const llvm::BasicBlock *> open;
    struct Visit {
      const llvm::BasicBlock *block;
      std::vector<const llvm::BasicBlock *> next;
    };
    std::vector<Visit> stack;
    const auto enter = [&](const llvm::BasicBlock *block) {
      reachable.insert(block);
      open.insert(block);
      stack.push_back({block, successors(*block)});
    };
    enter(&function.getEntryBlock());
    while (!stack.empty()) {
      Visit &visit = stack.back();
      if (visit.next.empty()) {
        open.erase(visit.block);
        stack.pop_back();
        continue;
      }
      const llvm::BasicBlock *next = visit.next.back();
      visit.next.pop_back();
      if (open.contains(next))
        gap("cpp.loop", "it has a loop", source(*visit.block->getTerminator()));
      if (!reachable.contains(next))
        enter(next);
    }
  }

  void ending(const llvm::Instruction &i) {
    const uint32_t where = source(i);
    // The value of a phi is assigned at the end of each block before it. There
    // are no loops, so no phi reads another one's old value.
    for (const llvm::BasicBlock *next : successors(*i.getParent()))
      for (const llvm::PHINode &phi : next->phis())
        if (phi_types.contains(&phi) || declare_value(phi)) {
          phi_types.insert(&phi);
          assign(name_of(phi),
                 operand(*phi.getIncomingValueForBlock(i.getParent()), i),
                 where);
        }

    if (const auto found = guard(*i.getParent())) {
      guarded(*found, i, where);
      return;
    }
    ir::Ending &end = *current->mutable_ending();
    end.set_source(where);
    if (const auto *branch = llvm::dyn_cast<llvm::UncondBrInst>(&i)) {
      end.set_goto_(name_of(*branch->getSuccessor(0)));
    } else if (const auto *branch = llvm::dyn_cast<llvm::CondBrInst>(&i)) {
      if (const llvm::ConstantInt *known = constant(branch->getCondition())) {
        end.set_goto_(name_of(*branch->getSuccessor(known->isZero() ? 1 : 0)));
        return;
      }
      ir::If &both = *end.mutable_if_();
      *both.mutable_condition() = operand(*branch->getCondition(), i);
      both.set_then(name_of(*branch->getSuccessor(0)));
      both.set_else_(name_of(*branch->getSuccessor(1)));
    } else if (const auto *choice = llvm::dyn_cast<llvm::SwitchInst>(&i)) {
      if (choice->getCondition()->getType()->isIntegerTy(1)) {
        unsupported(i);
        return;
      }
      ir::Switch &cases = *end.mutable_switch_();
      *cases.mutable_value() = operand(*choice->getCondition(), i);
      for (const auto &c : choice->cases()) {
        ir::Case &added = *cases.add_cases();
        added.set_value(bits(c.getCaseValue()->getValue()).value());
        added.set_block(name_of(*c.getCaseSuccessor()));
      }
      cases.set_else_(name_of(*choice->getDefaultDest()));
    } else if (const auto *back = llvm::dyn_cast<llvm::ReturnInst>(&i)) {
      if (const llvm::Value *value = back->getReturnValue())
        *end.mutable_return_() = operand(*value, i);
      else
        end.mutable_return_()->set_op(ir::OP_UNIT);
    } else if (llvm::isa<llvm::UnreachableInst>(i)) {
      end.set_unreachable("cpp.unreachable");
    } else if (llvm::isa<llvm::InvokeInst, llvm::ResumeInst>(i)) {
      gap("cpp.exception", "it handles an exception", where);
    } else if (llvm::isa<llvm::CallBrInst>(i)) {
      gap("cpp.inline-asm", "it uses inline assembly", where);
    } else {
      unsupported(i);
    }
  }

  /// A check of Clang's: an assertion, and on to the next block.
  void guarded(const Guard &found, const llvm::Instruction &i, uint32_t where) {
    const std::vector<std::string> known = checks_of_trap(found.trap);
    const bool assumption = known == std::vector<std::string>{"cpp.assumption"};
    const auto assumed = [](const llvm::User *user) {
      return llvm::isa<llvm::AssumeInst>(user);
    };
    // The same number stands for wrong arguments of some built-in functions.
    const bool other = assumption && !constant(found.condition) &&
                       llvm::none_of(found.condition->users(), assumed);
    if (known.empty() || other) {
      gap(found.trap >= 14 ? "cpp.memory" : "cpp.unsupported",
          "it needs a check of Clang's that is not translated yet, number " +
              std::to_string(found.trap),
          where);
      return;
    }
    if (const llvm::ConstantInt *result = constant(found.condition);
        result && result->isZero()) {
      current->mutable_ending()->set_source(where);
      current->mutable_ending()->set_unreachable(known.front());
      return;
    }
    if (known.size() == 1)
      check(operand(*found.condition, i), known.front(), where);
    else
      division(*found.condition, i, where);
    current->mutable_ending()->set_source(where);
    current->mutable_ending()->set_goto_(name_of(*found.next));
  }

  /// Clang tests the divisor and the quotient in one condition. Taken apart,
  /// the report can say which it was.
  void division(const llvm::Value &condition, const llvm::Instruction &i,
                uint32_t where) {
    const auto *both = llvm::dyn_cast<llvm::BinaryOperator>(&condition);
    if (both && both->getOpcode() == llvm::Instruction::And) {
      division(*both->getOperand(0), i, where);
      division(*both->getOperand(1), i, where);
      return;
    }
    const auto *compared = llvm::dyn_cast<llvm::ICmpInst>(&condition);
    const llvm::ConstantInt *with =
        compared ? constant(compared->getOperand(1)) : nullptr;
    const bool divisor = constant(&condition) ||
                         (with && with->isZero() &&
                          compared->getPredicate() == llvm::CmpInst::ICMP_NE);
    check(operand(condition, i),
          divisor ? "cpp.division-by-zero" : "cpp.signed-overflow", where);
  }

  // Statements

  ir::Statement &statement(uint32_t where) {
    ir::Statement &s = *current->add_statements();
    s.set_source(where);
    return s;
  }

  void assign(const std::string &name, ir::Expr value, uint32_t where) {
    ir::Assign &a = *statement(where).mutable_assign();
    a.set_target(name);
    *a.mutable_value() = std::move(value);
  }

  void check(ir::Expr condition, const std::string &id, uint32_t where) {
    ir::Assert &a = *statement(where).mutable_assert_();
    *a.mutable_condition() = std::move(condition);
    a.set_check(id);
  }

  /// Makes a local for the value of an instruction.
  bool declare_value(const llvm::Instruction &i) {
    const auto t = type(*i.getType(), "a value", source(i));
    if (t)
      declare(name_of(i), *t);
    return t.has_value();
  }

  void define(const llvm::Instruction &i, ir::Expr value) {
    if (declare_value(i))
      assign(name_of(i), std::move(value), source(i));
  }

  ir::Expr operand(const llvm::Value &value, const llvm::Instruction &user) {
    if (const llvm::ConstantInt *known = constant(&value))
      return value.getType()->isIntegerTy(1) ? boolean(known->isOne())
                                             : bits(known->getValue());
    if (llvm::isa<llvm::Argument, llvm::Instruction>(value))
      return variable(name_of(value));
    if (type(*value.getType(), "a value", source(user)))
      unsupported(user);
    return {};
  }

  // Instructions

  void instruction(const llvm::Instruction &i) {
    if (llvm::isa<llvm::PHINode>(i))
      return; // assigned by the blocks before it
    if (const auto *a = llvm::dyn_cast<llvm::AllocaInst>(&i))
      return local(*a);
    if (const auto *call = llvm::dyn_cast<llvm::CallInst>(&i))
      return this->call(*call);
    if (i.isAtomic())
      return gap("cpp.atomic", "it uses an atomic operation", source(i));
    if (const auto *load = llvm::dyn_cast<llvm::LoadInst>(&i))
      return this->load(*load);
    if (const auto *store = llvm::dyn_cast<llvm::StoreInst>(&i))
      return this->store(*store);
    if (llvm::isa<llvm::LandingPadInst>(i))
      return gap("cpp.exception", "it handles an exception", source(i));
    if (i.mayReadOrWriteMemory() || llvm::isa<llvm::GetElementPtrInst>(i))
      return gap("cpp.memory", "it uses memory", source(i));
    if (const auto *part = llvm::dyn_cast<llvm::ExtractValueInst>(&i))
      if (const auto found = overflows.find(part->getAggregateOperand());
          found != overflows.end())
        return define(i, variable(part->getIndices()[0] ? found->second.overflow
                                                        : found->second.value));
    for (const llvm::Value *value : i.operand_values())
      if (!type(*value->getType(), "a value", source(i)))
        return;

    const auto arg = [&](unsigned n) { return operand(*i.getOperand(n), i); };
    const bool truth = i.getOperand(0)->getType()->isIntegerTy(1);
    if (const auto *binary = llvm::dyn_cast<llvm::BinaryOperator>(&i))
      return truth ? logic(*binary) : arithmetic(*binary);
    if (const auto *compare = llvm::dyn_cast<llvm::ICmpInst>(&i))
      return comparison(*compare, truth);
    if (llvm::isa<llvm::SelectInst>(i))
      return define(i, apply(ir::OP_ITE, {arg(0), arg(1), arg(2)}));
    // No value is ever poison.
    if (llvm::isa<llvm::FreezeInst>(i))
      return define(i, arg(0));
    if (const auto *cast = llvm::dyn_cast<llvm::CastInst>(&i))
      return conversion(*cast, truth);
    unsupported(i);
  }

  void logic(const llvm::BinaryOperator &i) {
    const auto arg = [&](unsigned n) { return operand(*i.getOperand(n), i); };
    switch (i.getOpcode()) {
    case llvm::Instruction::And:
      return define(i, apply(ir::OP_AND, {arg(0), arg(1)}));
    case llvm::Instruction::Or:
      return define(i, apply(ir::OP_OR, {arg(0), arg(1)}));
    case llvm::Instruction::Xor:
      if (const llvm::ConstantInt *known = constant(i.getOperand(1));
          known && known->isOne())
        return define(i, apply(ir::OP_NOT, {arg(0)}));
      return define(i, apply(ir::OP_NE, {arg(0), arg(1)}));
    default:
      return unsupported(i);
    }
  }

  void arithmetic(const llvm::BinaryOperator &i) {
    using I = llvm::Instruction;
    const auto arg = [&](unsigned n) { return operand(*i.getOperand(n), i); };
    const auto *wrapping = llvm::dyn_cast<llvm::OverflowingBinaryOperator>(&i);
    const auto *exact = llvm::dyn_cast<llvm::PossiblyExactOperator>(&i);
    const auto *disjoint = llvm::dyn_cast<llvm::PossiblyDisjointInst>(&i);
    if ((wrapping && wrapping->hasNoUnsignedWrap()) ||
        (exact && exact->isExact()) || (disjoint && disjoint->isDisjoint()))
      return unsupported(i);
    const bool is_signed = wrapping && wrapping->hasNoSignedWrap();
    const unsigned width = i.getType()->getIntegerBitWidth();
    const uint32_t where = source(i);

    const auto simple = [&](ir::Op op) {
      define(i, apply(op, {arg(0), arg(1)}));
    };
    const auto wraps = [&](ir::Op op, ir::Op overflow) {
      if (is_signed)
        check(apply(ir::OP_NOT, {apply(overflow, {arg(0), arg(1)})}),
              "cpp.signed-overflow", where);
      simple(op);
    };
    const auto divides = [&](ir::Op op, bool signed_division) {
      check(apply(ir::OP_NE, {arg(1), bits(width, 0)}), "cpp.division-by-zero",
            where);
      if (signed_division)
        check(
            apply(ir::OP_NOT, {apply(ir::OP_SDIV_OVERFLOWS, {arg(0), arg(1)})}),
            "cpp.signed-overflow", where);
      simple(op);
    };
    const auto shifts = [&](ir::Op op) {
      if (is_signed)
        return unsupported(i);
      check(apply(ir::OP_ULT, {arg(1), bits(width, width)}), "cpp.shift-range",
            where);
      simple(op);
    };
    switch (i.getOpcode()) {
    case I::Add:
      return wraps(ir::OP_BVADD, ir::OP_SADD_OVERFLOWS);
    case I::Sub:
      return wraps(ir::OP_BVSUB, ir::OP_SSUB_OVERFLOWS);
    case I::Mul:
      return wraps(ir::OP_BVMUL, ir::OP_SMUL_OVERFLOWS);
    case I::UDiv:
      return divides(ir::OP_UDIV, false);
    case I::URem:
      return divides(ir::OP_UREM, false);
    case I::SDiv:
      return divides(ir::OP_SDIV, true);
    case I::SRem:
      return divides(ir::OP_SREM, true);
    case I::Shl:
      return shifts(ir::OP_SHL);
    case I::LShr:
      return shifts(ir::OP_LSHR);
    case I::AShr:
      return shifts(ir::OP_ASHR);
    case I::And:
      return simple(ir::OP_BVAND);
    case I::Or:
      return simple(ir::OP_BVOR);
    case I::Xor:
      return simple(ir::OP_BVXOR);
    default:
      return unsupported(i);
    }
  }

  void comparison(const llvm::ICmpInst &i, bool truth) {
    const auto compare = [&](ir::Op op, unsigned left) {
      define(i, apply(op, {operand(*i.getOperand(left), i),
                           operand(*i.getOperand(1 - left), i)}));
    };
    if (i.hasSameSign())
      return unsupported(i);
    using P = llvm::CmpInst;
    switch (i.getPredicate()) {
    case P::ICMP_EQ:
      return compare(ir::OP_EQ, 0);
    case P::ICMP_NE:
      return compare(ir::OP_NE, 0);
    default:
      if (truth)
        return unsupported(i);
    }
    switch (i.getPredicate()) {
    case P::ICMP_ULT:
      return compare(ir::OP_ULT, 0);
    case P::ICMP_ULE:
      return compare(ir::OP_ULE, 0);
    case P::ICMP_UGT:
      return compare(ir::OP_ULT, 1);
    case P::ICMP_UGE:
      return compare(ir::OP_ULE, 1);
    case P::ICMP_SLT:
      return compare(ir::OP_SLT, 0);
    case P::ICMP_SLE:
      return compare(ir::OP_SLE, 0);
    case P::ICMP_SGT:
      return compare(ir::OP_SLT, 1);
    case P::ICMP_SGE:
      return compare(ir::OP_SLE, 1);
    default:
      return unsupported(i);
    }
  }

  void conversion(const llvm::CastInst &i, bool truth) {
    if (!i.getType()->isIntegerTy()) {
      if (type(*i.getType(), "a value", source(i)))
        unsupported(i);
      return;
    }
    const unsigned width = i.getType()->getIntegerBitWidth();
    const auto arg = [&] { return operand(*i.getOperand(0), i); };
    switch (i.getOpcode()) {
    case llvm::Instruction::ZExt:
    case llvm::Instruction::SExt: {
      const bool is_signed = i.getOpcode() == llvm::Instruction::SExt;
      if (!is_signed && i.hasNonNeg())
        return unsupported(i);
      if (truth)
        return define(i, apply(ir::OP_ITE,
                               {arg(),
                                bits(is_signed ? llvm::APInt::getAllOnes(width)
                                               : llvm::APInt(width, 1)),
                                bits(width, 0)}));
      return define(
          i, apply(is_signed ? ir::OP_SEXT : ir::OP_ZEXT, {arg()}, {width}));
    }
    case llvm::Instruction::Trunc: {
      const auto &trunc = llvm::cast<llvm::TruncInst>(i);
      const unsigned from = i.getOperand(0)->getType()->getIntegerBitWidth();
      if (trunc.hasNoSignedWrap() || (trunc.hasNoUnsignedWrap() && width != 1))
        return unsupported(i);
      if (trunc.hasNoUnsignedWrap())
        check(apply(ir::OP_ULE, {arg(), bits(from, 1)}), "cpp.invalid-value",
              source(i));
      if (width == 1)
        return define(i, apply(ir::OP_EQ, {apply(ir::OP_TRUNC, {arg()}, {1}),
                                           bits(1, 1)}));
      return define(i, apply(ir::OP_TRUNC, {arg()}, {width}));
    }
    default:
      return unsupported(i);
    }
  }

  // Variables

  /// Whether a variable is only ever read and written as a whole, so that its
  /// address does not matter.
  static bool is_simple(const llvm::AllocaInst &a) {
    if (!a.getAllocatedType()->isIntegerTy() || a.isArrayAllocation() ||
        !a.isStaticAlloca())
      return false;
    return llvm::all_of(a.users(), [&](const llvm::User *user) {
      if (const auto *load = llvm::dyn_cast<llvm::LoadInst>(user))
        return load->isSimple() && load->getType() == a.getAllocatedType() &&
               !load->hasMetadata(llvm::LLVMContext::MD_range);
      if (const auto *store = llvm::dyn_cast<llvm::StoreInst>(user))
        return store->isSimple() && store->getPointerOperand() == &a &&
               store->getValueOperand()->getType() == a.getAllocatedType();
      const auto *call = llvm::dyn_cast<llvm::IntrinsicInst>(user);
      return call && call->isLifetimeStartOrEnd();
    });
  }

  /// Whether one store comes before every read, and no read can follow the
  /// beginning or end of the variable's life without that store in between.
  /// Then no flag is needed.
  bool always_written(const llvm::AllocaInst &a) const {
    std::vector<const llvm::Instruction *> loads, lifetimes;
    std::vector<const llvm::StoreInst *> stores;
    for (const llvm::User *user : a.users()) {
      if (const auto *store = llvm::dyn_cast<llvm::StoreInst>(user))
        stores.push_back(store);
      else
        (llvm::isa<llvm::LoadInst>(user) ? loads : lifetimes)
            .push_back(llvm::cast<llvm::Instruction>(user));
    }
    return llvm::any_of(stores, [&](const llvm::StoreInst *store) {
      return llvm::all_of(loads,
                          [&](const llvm::Instruction *load) {
                            return dominators.dominates(store, load);
                          }) &&
             llvm::all_of(lifetimes, [&](const llvm::Instruction *change) {
               return dominators.dominates(change, store) ||
                      llvm::none_of(loads, [&](const llvm::Instruction *load) {
                        return llvm::isPotentiallyReachable(change, load);
                      });
             });
    });
  }

  void local(const llvm::AllocaInst &a) {
    const uint32_t where = source(a);
    if (!is_simple(a)) {
      const auto found = source_names.find(&a);
      return gap("cpp.memory",
                 found == source_names.end()
                     ? "it keeps a temporary in memory"
                     : "it keeps `" + found->second + "` in memory",
                 where);
    }
    const auto t = type(*a.getAllocatedType(), "a variable", where);
    if (!t)
      return;
    const auto found = source_names.find(&a);
    declare(name_of(a), *t, found == source_names.end() ? "" : found->second);
    if (always_written(a))
      return;
    ir::Type flag;
    flag.mutable_bool_();
    const std::string &name = flags[&a] = beside(a, "initialized");
    declare(name, flag);
    // Any value would do. It is never read, since each read first asserts the
    // flag.
    assign(name_of(a),
           a.getAllocatedType()->isIntegerTy(1)
               ? boolean(false)
               : bits(a.getAllocatedType()->getIntegerBitWidth(), 0),
           where);
    assign(name, boolean(false), where);
  }

  void load(const llvm::LoadInst &i) {
    const auto *a = llvm::dyn_cast<llvm::AllocaInst>(i.getPointerOperand());
    if (!a || !is_simple(*a))
      return gap("cpp.memory", "it reads memory", source(i));
    if (const auto flag = flags.find(a); flag != flags.end())
      check(variable(flag->second), "cpp.uninitialized-read", source(i));
    define(i, variable(name_of(*a)));
  }

  void store(const llvm::StoreInst &i) {
    const auto *a = llvm::dyn_cast<llvm::AllocaInst>(i.getPointerOperand());
    if (!a || !is_simple(*a))
      return gap("cpp.memory", "it writes memory", source(i));
    assign(name_of(*a), operand(*i.getValueOperand(), i), source(i));
    if (const auto flag = flags.find(a); flag != flags.end())
      assign(flag->second, boolean(true), source(i));
  }

  // Calls

  void call(const llvm::CallInst &i) {
    const uint32_t where = source(i);
    if (i.isInlineAsm())
      return gap("cpp.inline-asm", "it uses inline assembly", where);
    const llvm::Function *callee = i.getCalledFunction();
    if (!callee)
      return gap("cpp.indirect-call", "it calls through a pointer", where);
    if (const auto *intrinsic = llvm::dyn_cast<llvm::IntrinsicInst>(&i))
      return this->intrinsic(*intrinsic);
    if (i.hasOperandBundles())
      return unsupported(i);

    if (callee->getName().starts_with("__cxa_"))
      return gap("cpp.exception", "it throws or catches", where);
    const auto info = infos.find(callee->getName().str());
    if (info == infos.end() || info->second.symbol.empty())
      return gap("cpp.undefined-callee",
                 "it calls `" +
                     (info == infos.end() || info->second.name.empty()
                          ? callee->getName().str()
                          : info->second.name) +
                     "`, which the project does not define",
                 where);
    auto signature =
        declaration(*callee, info->second,
                    "`" + info->second.name + "`, which it calls: ", where);
    if (!signature)
      return;
    if (!callee->doesNotThrow() && function.doesNotThrow())
      return gap("cpp.exception",
                 "it calls `" + info->second.name +
                     "`, which may throw, but may not throw itself",
                 where);
    signature->set_instance(info->second.instance);
    signature->set_symbol(info->second.symbol);
    result.callees.emplace(info->second.instance, *signature);

    std::vector<ir::Expr> args;
    for (const llvm::Use &arg : i.args())
      args.push_back(operand(*arg, i));
    const bool has_result = !i.getType()->isVoidTy();
    if (has_result && !declare_value(i))
      return;
    ir::Call &made = *statement(where).mutable_call();
    if (has_result)
      made.set_target(name_of(i));
    made.set_direct(info->second.instance);
    for (ir::Expr &arg : args)
      *made.add_args() = std::move(arg);
  }

  void intrinsic(const llvm::IntrinsicInst &i) {
    using namespace llvm;
    const uint32_t where = source(i);
    const auto arg = [&](unsigned n) {
      return operand(*i.getArgOperand(n), i);
    };
    if (i.isLifetimeStartOrEnd()) {
      const auto *a = dyn_cast<AllocaInst>(i.getArgOperand(0));
      if (const auto flag = flags.find(a); a && flag != flags.end())
        assign(flag->second, boolean(false), where);
      return;
    }
    if (const auto *with = dyn_cast<WithOverflowInst>(&i)) {
      // From __builtin_add_overflow and the like, or from Clang's checks.
      ir::Op value, overflow;
      const bool is_signed = with->isSigned();
      switch (with->getBinaryOp()) {
      case Instruction::Add:
        value = ir::OP_BVADD;
        overflow = is_signed ? ir::OP_SADD_OVERFLOWS : ir::OP_UADD_OVERFLOWS;
        break;
      case Instruction::Sub:
        value = ir::OP_BVSUB;
        overflow = is_signed ? ir::OP_SSUB_OVERFLOWS : ir::OP_USUB_OVERFLOWS;
        break;
      case Instruction::Mul:
        value = ir::OP_BVMUL;
        overflow = is_signed ? ir::OP_SMUL_OVERFLOWS : ir::OP_UMUL_OVERFLOWS;
        break;
      default:
        return unsupported(i);
      }
      const auto t = type(*i.getArgOperand(0)->getType(), "a value", where);
      if (!t || !t->has_bv())
        return unsupported(i);
      ir::Type truth;
      truth.mutable_bool_();
      const Overflow names{beside(i, "value"), beside(i, "overflow")};
      declare(names.value, *t);
      declare(names.overflow, truth);
      assign(names.value, apply(value, {arg(0), arg(1)}), where);
      assign(names.overflow, apply(overflow, {arg(0), arg(1)}), where);
      overflows[&i] = names;
      return;
    }
    switch (i.getIntrinsicID()) {
    case Intrinsic::assume:
      if (i.hasOperandBundles())
        return unsupported(i);
      return check(arg(0), "cpp.assumption", where);
    case Intrinsic::expect:
    case Intrinsic::expect_with_probability:
      return define(i, arg(0));
    case Intrinsic::bswap: {
      const unsigned width = i.getType()->getIntegerBitWidth();
      if (width / 8 > 16)
        return unsupported(i);
      // The lowest byte comes first, so it ends up highest.
      ir::Expr all = apply(ir::OP_EXTRACT, {arg(0)}, {7, 0});
      for (unsigned low = 8; low < width; low += 8)
        all = apply(
            ir::OP_CONCAT,
            {std::move(all), apply(ir::OP_EXTRACT, {arg(0)}, {low + 7, low})});
      return define(i, std::move(all));
    }
    case Intrinsic::objectsize:
      return gap("cpp.memory", "it uses memory", where);
    case Intrinsic::eh_typeid_for:
      return gap("cpp.exception", "it handles an exception", where);
    default:
      if (i.getCalledFunction()->getName().starts_with("llvm.mem"))
        return gap("cpp.memory", "it copies or fills memory", where);
      return unsupported(i);
    }
  }

  struct Overflow {
    std::string value, overflow;
  };

  const llvm::Function &function;
  const FunctionInfos &infos;
  SourceMap &sources;
  llvm::DominatorTree dominators;
  TranslatedFunction result;
  ir::Block *current = nullptr;
  std::set<const llvm::BasicBlock *> reachable;
  std::set<std::string> taken;
  std::map<const llvm::Value *, std::string> value_names, source_names;
  std::set<const llvm::PHINode *> phi_types;
  /// Whether a variable has a value, for those that are not always written.
  std::map<const llvm::AllocaInst *, std::string> flags;
  std::map<const llvm::Value *, Overflow> overflows;
};

} // namespace

uint32_t SourceMap::add(const llvm::DIFile *file, unsigned line,
                        unsigned column, bool synthesized) {
  llvm::SmallString<256> path(file->getFilename());
  if (!llvm::sys::path::is_absolute(path)) {
    path = file->getDirectory();
    llvm::sys::path::append(path, file->getFilename());
  }
  llvm::sys::path::remove_dots(path, true);
  line = std::max(line, 1u);
  column = std::max(column, 1u);
  ir::Location l;
  l.set_file(files.name(path.str()));
  l.set_begin_line(line);
  l.set_begin_column(column);
  l.set_end_line(line);
  l.set_end_column(column);
  if (const auto found = sources.getFileManager().getOptionalFileRef(path)) {
    const clang::SourceLocation at =
        sources.translateFileLineCol(&found->getFileEntry(), line, column);
    if (at.isValid())
      l.set_end_column(column +
                       clang::Lexer::MeasureTokenLength(at, sources, language));
  }
  return add(std::move(l), synthesized);
}

uint32_t SourceMap::add(const ir::Location &location) {
  return add(location, true);
}

uint32_t SourceMap::add(ir::Location location, bool synthesized) {
  ir::SourceEntry entry;
  entry.set_synthesized(synthesized);
  *entry.mutable_location() = std::move(location);
  const auto [found, added] = known.try_emplace(
      entry.SerializeAsString(), static_cast<uint32_t>(entries.size() + 1));
  if (added)
    entries.push_back(std::move(entry));
  return found->second;
}

TranslatedFunction translate(const llvm::Function &function,
                             const FunctionInfos &infos, SourceMap &sources) {
  return Translator(function, infos, sources)
      .run(infos.at(function.getName().str()));
}

} // namespace stemma
