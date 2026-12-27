#include "translate.h"

#include <set>

#include <clang/Basic/FileManager.h>
#include <clang/Lex/Lexer.h>
#include <llvm/ADT/StringExtras.h>
#include <llvm/IR/DataLayout.h>
#include <llvm/IR/DebugInfoMetadata.h>
#include <llvm/IR/DebugProgramInstruction.h>
#include <llvm/IR/Dominators.h>
#include <llvm/IR/InstrTypes.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/IntrinsicInst.h>
#include <llvm/IR/Operator.h>

#include "checks.h"
#include "made_loops.h"

namespace stemma {

namespace ir = core::v1;

namespace {

/// The reader's limits. A function that exceeds them is a gap, so that it does
/// not make the whole package invalid.
constexpr uint64_t blocks_times_locals = 1 << 28;
constexpr unsigned widest = 65536;

constexpr const char *exception = "cpp.exception";

/// Clang's numbers for a pointer used for a type, and for one that is moved.
constexpr uint64_t type_trap = 22, offset_trap = 19;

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
      : function(function), infos(infos), sources(sources), dominators() {
    if (!function.isDeclaration())
      dominators.recalculate(const_cast<llvm::Function &>(function));
  }

  TranslatedFunction run(const FunctionInfo &info, ir::View view) {
    result.info = info;
    ir::Program &program = result.program;
    program.set_instance(info.instance);
    program.set_symbol(info.symbol);
    program.set_view(view);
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
    if (function.isDeclaration()) {
      gap("cpp.indirect-call",
          "it is virtual, and which function a call reaches is only known "
          "when the program runs",
          start());
      return std::move(result);
    }
    find_blocks();
    find_tests();
    find_variables();
    uint32_t number = 0;
    for (const llvm::BasicBlock &block : function) {
      block_number = number++;
      if (reachable.contains(&block)) {
        current = program.add_blocks();
        current->set_name(name_of(block));
        result.block_numbers[name_of(block)] = block_number;
        if (const auto loop = loops.find(&block); loop != loops.end())
          current->set_loop(loop->second);
        if (block.isEntryBlock())
          references();
        instruction_number = 0;
        for (const llvm::Instruction &i : block) {
          if (i.isTerminator())
            ending(i);
          else
            instruction(i);
          ++instruction_number;
        }
      }
    }
    if (static_cast<uint64_t>(program.blocks_size()) *
            static_cast<uint64_t>(program.locals_size()) >
        blocks_times_locals)
      gap("cpp.unsupported", "it is too large", start());
    if (!result.gaps.empty()) {
      program.clear_blocks();
      program.clear_locals();
      result.callees.clear();
      result.globals.clear();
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
    const auto known = value_names.find(&value);
    std::string name =
        (known == value_names.end() ? "call" : known->second) + "." + what;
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
    if (t.isPointerTy() && t.getPointerAddressSpace() == 0) {
      result.mutable_ptr();
      return result;
    }
    if (t.isFPOrFPVectorTy())
      gap("cpp.floating-point", what + " is a floating-point number", where);
    else
      gap("cpp.class-value", what + " is a class or array", where);
    return std::nullopt;
  }

  ir::Type record(const SmallClass &small) {
    ir::Type t;
    t.set_rec(small.type);
    return t;
  }

  /// A parameter or result. Clang marks those that must have a value. An
  /// integer or pointer that is not marked carries the bytes of a class.
  std::optional<ir::Type> passed(const llvm::Type &t, bool must_have_value,
                                 const std::string &what, uint32_t where) {
    if ((t.isIntegerTy() || t.isPointerTy()) && !must_have_value) {
      gap("cpp.class-value", what + " is a class", where);
      return std::nullopt;
    }
    return type(t, what, where);
  }

  static const SmallClass *small_parameter(const FunctionInfo &about,
                                           unsigned number) {
    if (number >= about.parameters.size() || !about.parameters[number].small)
      return nullptr;
    return &*about.parameters[number].small;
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
      const auto *known = a.getArgNo() < about.parameters.size()
                              ? &about.parameters[a.getArgNo()]
                              : nullptr;
      const bool in_memory =
          a.hasStructRetAttr()
              ? !known || !known->refers
              : a.hasByValAttr() ||
                    (known && known->in_memory && !known->refers);
      if (in_memory) {
        gap("cpp.class-value",
            a.hasStructRetAttr() ? whose + "the result is a class in memory"
                                 : what + " is a class in memory",
            where);
        complete = false;
      } else if (a.getType()->isPointerTy() && about.parameters.empty()) {
        // It cannot be told whether it is a pointer in the source.
        gap("cpp.class-value", what + " is not one of the source", where);
        complete = false;
      } else if (const SmallClass *small = small_parameter(about, a.getArgNo()))
        *d.add_params() = record(*small);
      else if (known && known->carried)
        d.add_params()->mutable_ptr();
      else if (a.hasStructRetAttr())
        // Clang does not mark it, but it always has a value.
        d.add_params()->mutable_ptr();
      else if (const auto t = passed(*a.getType(),
                                     a.hasAttribute(llvm::Attribute::NoUndef),
                                     what, where))
        *d.add_params() = *t;
      else
        complete = false;
    }
    if (about.small_result) {
      *d.mutable_returns() = record(*about.small_result);
    } else if (about.carried_result) {
      // Behind the others, so that those keep their places.
      d.add_params()->mutable_ptr();
      d.mutable_returns()->mutable_unit();
    } else if (const auto t =
                   passed(*f.getReturnType(),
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
    if (!f.doesNotThrow() && infos.exceptions) {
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
      const SmallClass *small = small_parameter(result.info, a.getArgNo());
      const auto *known = a.getArgNo() < result.info.parameters.size()
                              ? &result.info.parameters[a.getArgNo()]
                              : nullptr;
      if (known && known->refers)
        *param.mutable_refers() = *known->refers;
      param.set_source_name(small || a.hasStructRetAttr() ? known->name
                                                          : a.getName().str());
      if (small)
        parts[&a] = parts_of(name_of(a), *small);
      if (known && known->carried) {
        carried[&a] = {variable(name_of(a)), known->carried->data};
        param.set_source_name(known->name);
      }
    }
    if (const auto &made = result.info.carried_result) {
      ir::Variable &param = *result.program.add_params();
      while (!taken.insert(result_name).second)
        result_name += "'";
      param.set_name(result_name);
      param.mutable_type()->mutable_ptr();
      param.set_source_name("(result)");
      *param.mutable_refers() = made->refers;
    }
    *result.program.mutable_returns() = found->returns();
    *result.program.mutable_raises() = found->raises();
  }

  /// What the caller has checked when it made a reference to pass it on, and
  /// for `this`. A function that is called from outside asks for the same.
  void references() {
    const uint32_t where = start();
    for (const llvm::Argument &a : function.args()) {
      if (!a.getType()->isPointerTy() || parts.contains(&a))
        continue;
      const ir::Expr pointer = variable(name_of(a));
      if (a.hasNonNullAttr()) {
        ir::Expr null;
        null.set_op(ir::OP_NULL_PTR);
        check(apply(ir::OP_NE, {pointer, std::move(null)}), "cpp.null-pointer",
              where);
      }
      if (const uint64_t bytes = a.getDereferenceableBytes()) {
        check(apply(ir::OP_LIVE, {pointer}), "cpp.lifetime", where);
        check(apply(ir::OP_IN_BOUNDS, {pointer, bits(64, bytes)}),
              "cpp.out-of-bounds", where);
      }
      if (const uint64_t by = a.getParamAlign().valueOrOne().value(); by > 1)
        check(apply(ir::OP_ALIGNED, {pointer, bits(64, by)}), "cpp.misaligned",
              where);
    }
  }

  // Control flow

  /// Finds the blocks that can be reached, and the loops.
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
        loop(*visit.block, *next);
      if (!reachable.contains(next))
        enter(next);
    }
  }

  /// A jump back to an earlier block. Clang notes where the loop is written.
  void loop(const llvm::BasicBlock &from, const llvm::BasicBlock &head) {
    const llvm::Instruction &jump = *from.getTerminator();
    const uint32_t where = source(jump);
    if (!dominators.dominates(&head, &from))
      return gap("cpp.loop", "it has a loop with more than one way in", where);
    // A `continue` that ends the life of a variable has no note of its own, but
    // the other jumps to the same place have.
    const llvm::DILocation *written = noted_loop(jump);
    for (const llvm::BasicBlock *other : llvm::predecessors(&head))
      if (!written && dominators.dominates(&head, other))
        written = noted_loop(*other->getTerminator());
    if (!written)
      return gap("cpp.loop", "it has a loop made with `goto`", where);
    std::vector<std::string> found;
    const std::string file = sources.name(written->getFile());
    for (const FunctionInfo::Loop &loop : result.info.loops)
      if (loop.location.file() == file &&
          loop.location.begin_line() == written->getLine() &&
          loop.location.begin_column() == written->getColumn())
        found.push_back(loop.id);
    if (found.size() != 1)
      return gap("cpp.loop",
                 "it has a loop whose place in the source is unclear", where);
    const auto [known, added] = loops.try_emplace(&head, found.front());
    const bool again = added && llvm::count_if(loops, [&](const auto &l) {
                                  return l.second == found.front();
                                }) > 1;
    if (known->second != found.front() || again)
      gap("cpp.loop", "it has a loop whose place in the source is unclear",
          where);
  }

  void ending(const llvm::Instruction &i) {
    const uint32_t where = source(i);
    // The value of a phi is assigned at the end of each block before it.
    const auto next_blocks = successors(*i.getParent());
    for (const llvm::BasicBlock *next : next_blocks)
      for (const llvm::PHINode &phi : next->phis()) {
        const llvm::Value &value = *phi.getIncomingValueForBlock(i.getParent());
        const auto *other = llvm::dyn_cast<llvm::PHINode>(&value);
        // One phi would read the new value of another, or a block after the
        // loop the new value of this one.
        if ((other && other != &phi && other->getParent() == next) ||
            (next_blocks.size() > 1 &&
             dominators.dominates(next, i.getParent())))
          return gap("cpp.unsupported",
                     "it has a loop with values that depend on each other",
                     where);
        if (phi_types.contains(&phi) || declare_value(phi)) {
          phi_types.insert(&phi);
          assign(name_of(phi), operand(value, i), where);
        }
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
      if (const auto &made = result.info.carried_result) {
        const llvm::Value &value = *back->getReturnValue();
        const auto from = carrier(value, i);
        if (!from)
          return gap("cpp.class-value", "it returns the bytes of a class",
                     where);
        copy_class(variable(result_name), *from, made->size.data, where);
      }
      // The result is in a local by now, so nothing below reads this memory.
      for (const llvm::AllocaInst *a : until_return)
        *statement(where).mutable_free() = variable(name_of(*a));
      if (const llvm::Value *value = back->getReturnValue();
          value && !result.info.carried_result)
        *end.mutable_return_() =
            result.info.small_result
                ? whole(*value, *result.info.small_result, i)
                : operand(*value, i);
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
    if (const auto known = known_value(*found.condition);
        known && known->isOne()) {
      current->mutable_ending()->set_source(where);
      current->mutable_ending()->set_goto_(name_of(*found.next));
      return;
    }
    if (found.trap == type_trap || found.trap == offset_trap) {
      // Moving a pointer has checks of its own.
      if (found.trap == type_trap)
        use_of_pointer(*found.condition, where);
      current->mutable_ending()->set_source(where);
      current->mutable_ending()->set_goto_(name_of(*found.next));
      return;
    }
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
    if (const auto known = known_value(value))
      return value.getType()->isIntegerTy(1) ? boolean(known->isOne())
                                             : bits(*known);
    if (parts.contains(&value)) {
      gap("cpp.class-value", "it uses the bytes of a class as a number",
          source(user));
      return {};
    }
    if (carried.contains(&value)) {
      gap("cpp.class-value", "it uses the bytes of a class", source(user));
      return {};
    }
    if (const llvm::ConstantInt *known = constant(&value))
      return value.getType()->isIntegerTy(1) ? boolean(known->isOne())
                                             : bits(known->getValue());
    if (llvm::isa<llvm::Argument, llvm::Instruction>(value))
      return variable(name_of(value));
    if (llvm::isa<llvm::ConstantPointerNull>(value)) {
      ir::Expr null;
      null.set_op(ir::OP_NULL_PTR);
      return null;
    }
    if (value.getType()->isPointerTy()) {
      const auto [global, offset] = global_of(value);
      if (const std::string name = global ? use(*global) : ""; !name.empty()) {
        ir::Expr address;
        address.set_op(ir::OP_GLOBAL);
        address.set_name(name);
        return offset ? apply(ir::OP_PTR_ADD,
                              {std::move(address), bits(64, offset)})
                      : address;
      }
      gap("cpp.memory",
          "it uses the address of a function, or of a global variable that is "
          "not a plain constant",
          source(user));
      return {};
    }
    if (type(*value.getType(), "a value", source(user)))
      unsupported(user);
    return {};
  }

  // Constants. Only those are known to hold the same bytes at any time.

  /// The global variable that an address is in, and how far.
  std::pair<const llvm::GlobalVariable *, uint64_t>
  global_of(const llvm::Value &pointer) const {
    if (!pointer.getType()->isPointerTy() ||
        !llvm::isa<llvm::Constant>(pointer))
      return {nullptr, 0};
    llvm::APInt offset(64, 0);
    const auto *found = llvm::dyn_cast<llvm::GlobalVariable>(
        pointer.stripAndAccumulateInBoundsConstantOffsets(
            function.getDataLayout(), offset));
    return {offset.isNegative() ? nullptr : found, offset.getZExtValue()};
  }

  /// Adds a constant to the package and returns its name, or an empty string if
  /// it is not one, or not all of its bytes are known.
  std::string use(const llvm::GlobalVariable &g) {
    if (!g.isConstant() || !g.hasDefinitiveInitializer() || g.isThreadLocal() ||
        g.isExternallyInitialized() || g.getAddressSpace())
      return "";
    if (const auto known = constants.find(&g); known != constants.end())
      return known->second;
    // Without a name that the linker knows, it is one for each function: an
    // inline function in two files would otherwise use two.
    const char *kind =
        result.program.view() == ir::VIEW_SAFETY ? "/constant " : "/released ";
    const std::string name =
        g.hasLocalLinkage()
            ? result.info.instance + kind + std::to_string(constants.size() + 1)
            : g.getName().str();
    const llvm::DataLayout &layout = function.getDataLayout();
    const uint64_t size =
        layout.getTypeAllocSize(g.getValueType()).getFixedValue();
    if (!size || size > widest)
      return "";
    std::vector<std::optional<uint8_t>> bytes(size);
    if (!add_bytes(*g.getInitializer(), 0, bytes) ||
        !llvm::all_of(bytes, [](const auto &byte) { return byte.has_value(); }))
      return "";
    ir::Global made;
    made.set_name(name);
    llvm::raw_string_ostream type(*made.mutable_source_type());
    g.getValueType()->print(type, false, true);
    made.set_size(size);
    made.set_align(layout.getPreferredAlign(&g).value());
    if (g.getAlign())
      made.set_align(g.getAlign()->value());
    std::string all;
    for (const auto &byte : bytes)
      all += static_cast<char>(*byte);
    made.set_constant(all);
    result.globals.emplace(name, std::move(made));
    constants.emplace(&g, name);
    return name;
  }

  /// Returns false for anything but numbers and null pointers. Bytes between
  /// fields are left without a value.
  bool add_bytes(const llvm::Constant &c, uint64_t at,
                 std::vector<std::optional<uint8_t>> &bytes) const {
    const llvm::DataLayout &layout = function.getDataLayout();
    const uint64_t size = layout.getTypeStoreSize(c.getType()).getFixedValue();
    if (llvm::isa<llvm::ConstantAggregateZero, llvm::ConstantPointerNull>(c)) {
      for (uint64_t i = 0; i < size; ++i)
        bytes.at(at + i) = 0;
      return true;
    }
    if (const auto *number = llvm::dyn_cast<llvm::ConstantInt>(&c)) {
      const llvm::APInt &value = number->getValue();
      if (value.getBitWidth() % 8)
        return false;
      for (uint64_t i = 0; i < size; ++i)
        bytes.at(at + (layout.isLittleEndian() ? i : size - 1 - i)) =
            static_cast<uint8_t>(
                value.extractBitsAsZExtValue(8, static_cast<unsigned>(8 * i)));
      return true;
    }
    if (!llvm::isa<llvm::ConstantStruct, llvm::ConstantArray,
                   llvm::ConstantDataArray>(c))
      return false;
    auto *type = llvm::dyn_cast<llvm::StructType>(c.getType());
    for (unsigned i = 0; const llvm::Constant *part = c.getAggregateElement(i);
         ++i) {
      const uint64_t offset =
          type ? layout.getStructLayout(type)
                     ->getElementOffset(i)
                     .getFixedValue()
               : i * layout.getTypeAllocSize(part->getType()).getFixedValue();
      if (!add_bytes(*part, at + offset, bytes))
        return false;
    }
    return true;
  }

  /// Writing to a constant is undefined, however the pointer was made.
  bool writes_constant(const llvm::Value &pointer, uint32_t where) {
    if (!global_of(pointer).first)
      return false;
    gap("cpp.memory", "it writes to a global variable", where);
    return true;
  }

  // Instructions

  void instruction(const llvm::Instruction &i) {
    if (llvm::isa<llvm::PHINode>(i))
      return; // assigned by the blocks before it
    if (tests.contains(&i))
      return; // what it is for has checks of its own
    if (about_place(i))
      return;
    if (const auto *a = llvm::dyn_cast<llvm::AllocaInst>(&i))
      return local(*a);
    if (const auto *call = llvm::dyn_cast<llvm::CallInst>(&i))
      return this->call(*call);
    if (i.isAtomic())
      return atomic(i);
    if (const auto *load = llvm::dyn_cast<llvm::LoadInst>(&i))
      return this->load(*load);
    if (const auto *store = llvm::dyn_cast<llvm::StoreInst>(&i))
      return this->store(*store);
    if (const auto *cast = llvm::dyn_cast<llvm::CastInst>(&i);
        cast && (resized(*cast) || only_pointer(*cast)))
      return;
    if (llvm::isa<llvm::LandingPadInst>(i))
      return gap("cpp.exception", "it handles an exception", source(i));
    if (const auto *moved = llvm::dyn_cast<llvm::GetElementPtrInst>(&i))
      return move(*moved);
    if (i.mayReadOrWriteMemory())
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
    if (i.getOperand(0)->getType()->isPointerTy() && !i.isEquality())
      return gap("cpp.memory", "it compares which of two pointers is less",
                 source(i));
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

  /// Whether it is Clang's way to pass a class that holds one pointer.
  bool only_pointer(const llvm::CastInst &i) {
    if (llvm::isa<llvm::PtrToIntInst>(i)) {
      if (!result.info.small_result || !i.getType()->isIntegerTy(64) ||
          !llvm::all_of(i.users(), [](const llvm::User *user) {
            return llvm::isa<llvm::ReturnInst>(user);
          }))
        return false;
      parts[&i] = {{0, 64, true, operand(*i.getOperand(0), i)}};
      return true;
    }
    const auto known = parts.find(i.getOperand(0));
    if (!llvm::isa<llvm::IntToPtrInst>(i) || known == parts.end() ||
        known->second.size() != 1 || !known->second[0].pointer ||
        known->second[0].offset)
      return false;
    define(i, known->second[0].value);
    return true;
  }

  void conversion(const llvm::CastInst &i, bool truth) {
    if (llvm::isa<llvm::PtrToIntInst, llvm::IntToPtrInst>(i))
      return gap("cpp.memory",
                 "it turns a pointer into a number, or a number into a pointer",
                 source(i));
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
    if (!(a.getAllocatedType()->isIntegerTy() ||
          a.getAllocatedType()->isPointerTy()) ||
        a.isArrayAllocation() || !a.isStaticAlloca())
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

  /// Whether control can go from one instruction to some others without passing
  /// a third kind on the way.
  bool reaches(const llvm::Instruction &from,
               const std::vector<const llvm::Instruction *> &to,
               const std::vector<const llvm::Instruction *> &passing) const {
    std::set<const llvm::BasicBlock *> seen;
    std::vector<const llvm::Instruction *> next = {from.getNextNode()};
    while (!next.empty()) {
      const llvm::Instruction *i = next.back();
      next.pop_back();
      for (; i; i = i->getNextNode()) {
        if (llvm::is_contained(to, i))
          return true;
        if (llvm::is_contained(passing, i))
          break;
        if (i->isTerminator())
          for (const llvm::BasicBlock *block : successors(*i->getParent()))
            if (seen.insert(block).second)
              next.push_back(&block->front());
      }
    }
    return false;
  }

  /// Whether one store comes before every read, and no read can follow the
  /// beginning or end of the variable's life without that store in between.
  /// Then no flag is needed.
  struct Accesses {
    std::vector<const llvm::Instruction *> stores, loads, lifetimes;
  };
  bool always_written(const llvm::AllocaInst &a) const {
    Accesses all;
    for (const llvm::User *user : a.users())
      (llvm::isa<llvm::StoreInst>(user)  ? all.stores
       : llvm::isa<llvm::LoadInst>(user) ? all.loads
                                         : all.lifetimes)
          .push_back(llvm::cast<llvm::Instruction>(user));
    return always_written(all);
  }
  bool always_written(const Accesses &all) const {
    const auto &[stores, loads, lifetimes] = all;
    return llvm::any_of(stores, [&](const llvm::Instruction *store) {
      return llvm::all_of(loads,
                          [&](const llvm::Instruction *load) {
                            return dominators.dominates(store, load);
                          }) &&
             llvm::all_of(lifetimes, [&](const llvm::Instruction *change) {
               return !reaches(*change, loads, {store});
             });
    });
  }

  void local(const llvm::AllocaInst &a) {
    const uint32_t where = source(a);
    if (class_variable(&a))
      return declare_fields(a, where);
    const auto found = source_names.find(&a);
    if (!is_simple(a)) {
      if (!regions.contains(&a))
        return;
      // A claim about a loop can name a variable of a class, or a number.
      const llvm::Type &kept = *a.getAllocatedType();
      ir::Type pointer;
      pointer.mutable_ptr();
      declare(name_of(a), pointer,
              found == source_names.end() ||
                      !(kept.isStructTy() || kept.isIntegerTy())
                  ? ""
                  : found->second);
      if (!regions.at(&a).begin)
        make(a, where);
      return;
    }
    const auto t = type(*a.getAllocatedType(), "a variable", where);
    if (!t)
      return;
    declare(name_of(a), *t, found == source_names.end() ? "" : found->second);
    if (always_written(a))
      return;
    ir::Type flag;
    flag.mutable_bool_();
    const std::string &name = flags[&a] = beside(a, "initialized");
    declare(name, flag);
    // Any value would do. It is never read, since each read first asserts the
    // flag.
    ir::Expr any;
    any.set_op(ir::OP_NULL_PTR);
    if (a.getAllocatedType()->isIntegerTy())
      any = a.getAllocatedType()->isIntegerTy(1)
                ? boolean(false)
                : bits(a.getAllocatedType()->getIntegerBitWidth(), 0);
    assign(name_of(a), std::move(any), where);
    assign(name, boolean(false), where);
  }

  void load(const llvm::LoadInst &i) {
    if (only_carried(i))
      return; // whoever takes the class copies it from memory
    if (const auto at = place_of(i.getPointerOperand()))
      return load_fields(i, *at);
    const auto *a = llvm::dyn_cast<llvm::AllocaInst>(i.getPointerOperand());
    if (!a || !is_simple(*a)) {
      read(i);
    } else {
      if (const auto flag = flags.find(a); flag != flags.end())
        check(variable(flag->second), "cpp.uninitialized-read", source(i));
      define(i, variable(name_of(*a)));
    }
    // What a reference has to be.
    if (i.hasMetadata(llvm::LLVMContext::MD_nonnull))
      check(not_null(i, i), "cpp.null-pointer", source(i));
    if (const llvm::MDNode *align =
            i.getMetadata(llvm::LLVMContext::MD_align)) {
      const auto by =
          llvm::mdconst::extract<llvm::ConstantInt>(align->getOperand(0))
              ->getZExtValue();
      if (by > 1)
        check(apply(ir::OP_ALIGNED, {operand(i, i), bits(64, by)}),
              "cpp.misaligned", source(i));
    }
  }

  void store(const llvm::StoreInst &i) {
    if (const auto at = place_of(i.getPointerOperand()))
      return store_fields(i, *at);
    const auto *a = llvm::dyn_cast<llvm::AllocaInst>(i.getPointerOperand());
    if (!a || !is_simple(*a))
      return write(i);
    assign(name_of(*a), operand(*i.getValueOperand(), i), source(i));
    if (const auto flag = flags.find(a); flag != flags.end())
      assign(flag->second, boolean(true), source(i));
  }

  // Classes made of integers. A variable of such a class, whose address is only
  // used to reach its fields, becomes one variable for each field.

  /// Bits of a value that hold a field.
  struct Part {
    uint64_t offset, width;
    bool pointer;
    ir::Expr value;
  };

  struct Slot {
    /// In bits, from the start of the variable.
    uint64_t offset, width;
    bool pointer;
    std::string name, flag;
    Accesses accesses;
  };
  struct ClassVariable {
    const llvm::AllocaInst *memory;
    /// In bits.
    uint64_t size;
    std::vector<Slot> slots;

    std::vector<std::pair<uint64_t, uint64_t>> layout() const {
      std::vector<std::pair<uint64_t, uint64_t>> all;
      for (const Slot &slot : slots)
        all.emplace_back(slot.offset, slot.width);
      return all;
    }
    Slot *exactly(uint64_t offset, uint64_t width) {
      const auto found = llvm::find_if(slots, [&](const Slot &slot) {
        return slot.offset == offset && slot.width == width;
      });
      return found == slots.end() ? nullptr : &*found;
    }
    /// The fields in a range of bits, or nothing if it cuts one in two.
    std::optional<std::vector<Slot *>> inside(uint64_t offset, uint64_t width) {
      std::vector<Slot *> found;
      for (Slot &slot : slots) {
        const uint64_t end = slot.offset + slot.width;
        if (end <= offset || slot.offset >= offset + width)
          continue;
        if (slot.offset < offset || end > offset + width)
          return std::nullopt;
        found.push_back(&slot);
      }
      return found;
    }
  };
  struct Place {
    ClassVariable *variable;
    /// In bits.
    uint64_t offset;
  };

  /// The variable and constant offset that a pointer is made of.
  std::pair<const llvm::AllocaInst *, uint64_t>
  base_of(const llvm::Value *pointer) const {
    const llvm::DataLayout &layout = function.getDataLayout();
    llvm::APInt offset(layout.getIndexTypeSizeInBits(pointer->getType()), 0);
    const auto *a = llvm::dyn_cast<llvm::AllocaInst>(
        pointer->stripAndAccumulateInBoundsConstantOffsets(layout, offset));
    if (!a || offset.isNegative() || offset.getActiveBits() > 32)
      return {nullptr, 0};
    return {a, offset.getZExtValue() * 8};
  }

  std::optional<Place> place_of(const llvm::Value *pointer) {
    const auto [a, offset] = base_of(pointer);
    ClassVariable *variable = class_variable(a);
    if (!variable)
      return std::nullopt;
    return Place{variable, offset};
  }

  /// Null if the variable is not of such a class, or its address is used for
  /// anything else.
  ClassVariable *class_variable(const llvm::AllocaInst *a) {
    if (!a)
      return nullptr;
    const auto [known, added] = class_variables.try_emplace(a);
    if (added) {
      std::optional<ClassVariable> found = fields_of(*a);
      if (found && (llvm::any_of(found->slots,
                                 [](const Slot &s) { return s.pointer; }) ||
                    !uses(*a, *found)))
        found.reset();
      known->second = std::move(found);
    }
    return known->second ? &*known->second : nullptr;
  }

  /// The fields, without a look at the uses.
  std::optional<ClassVariable> fields_of(const llvm::AllocaInst &a) const {
    if (a.isArrayAllocation() || !a.isStaticAlloca())
      return std::nullopt;
    const llvm::DataLayout &layout = function.getDataLayout();
    ClassVariable variable{
        &a, layout.getTypeSizeInBits(a.getAllocatedType()).getFixedValue(), {}};
    if (auto *type = llvm::dyn_cast<llvm::StructType>(a.getAllocatedType())) {
      const llvm::StructLayout *places = layout.getStructLayout(type);
      for (unsigned i = 0; i < type->getNumElements(); ++i) {
        const llvm::Type &held = *type->getElementType(i);
        if (!held.isIntegerTy() && !held.isPointerTy()) {
          // Clang adds padding at the end as an array of bytes. If it is a
          // field of the source after all, then any use of it is a gap.
          const auto *bytes = llvm::dyn_cast<llvm::ArrayType>(&held);
          if (bytes && bytes->getElementType()->isIntegerTy(8) &&
              i + 1 == type->getNumElements())
            continue;
          return std::nullopt;
        }
        const uint64_t width =
            layout.getTypeSizeInBits(type->getElementType(i)).getFixedValue();
        if (width % 8)
          return std::nullopt;
        variable.slots.push_back({places->getElementOffsetInBits(i),
                                  width,
                                  held.isPointerTy(),
                                  {},
                                  {},
                                  {}});
      }
      return variable.slots.empty() ? std::nullopt : std::optional(variable);
    }
    if (!a.getAllocatedType()->isIntegerTy() &&
        !a.getAllocatedType()->isArrayTy())
      return std::nullopt;
    // Clang copies a class to an integer or a pair of them before it passes it
    // on, if the two differ in size.
    for (const llvm::User *user : a.users())
      if (const auto *copy = llvm::dyn_cast<llvm::MemCpyInst>(user);
          copy && copy->getRawDest() == &a) {
        const auto [from, offset] = base_of(copy->getRawSource());
        if (!from || offset || !from->getAllocatedType()->isStructTy())
          return std::nullopt;
        auto source = fields_of(*from);
        if (!source ||
            source->slots.back().offset + source->slots.back().width >
                variable.size)
          return std::nullopt;
        variable.slots = source->slots;
        return variable;
      }
    return std::nullopt;
  }

  /// Looks at all uses of a variable's address and lists the accesses to each
  /// field. Returns false if some use is not one the translation covers.
  bool uses(const llvm::AllocaInst &a, ClassVariable &variable) const {
    std::vector<const llvm::Value *> pointers = {&a};
    const auto range = [&](uint64_t offset, uint64_t width,
                           std::vector<const llvm::Instruction *> Accesses::*to,
                           const llvm::Instruction &i) {
      const auto found = variable.inside(offset, width);
      if (!found || found->empty() || offset + width > variable.size)
        return false;
      for (Slot *slot : *found)
        (slot->accesses.*to).push_back(&i);
      return true;
    };
    while (!pointers.empty()) {
      const llvm::Value *pointer = pointers.back();
      pointers.pop_back();
      const uint64_t offset = base_of(pointer).second;
      if (base_of(pointer).first != &a || offset >= variable.size)
        return false;
      for (const llvm::User *user : pointer->users()) {
        if (llvm::isa<llvm::GetElementPtrInst>(user)) {
          pointers.push_back(user);
        } else if (const auto *load = llvm::dyn_cast<llvm::LoadInst>(user)) {
          if (!load->isSimple() || !load->getType()->isIntegerTy() ||
              only_carried(*load) ||
              load->hasMetadata(llvm::LLVMContext::MD_range) ||
              !range(offset, load->getType()->getIntegerBitWidth(),
                     &Accesses::loads, *load))
            return false;
        } else if (const auto *store = llvm::dyn_cast<llvm::StoreInst>(user)) {
          const llvm::Type &type = *store->getValueOperand()->getType();
          if (!store->isSimple() || store->getValueOperand() == pointer ||
              is_carried(*store->getValueOperand()) || !type.isIntegerTy() ||
              !range(offset, type.getIntegerBitWidth(), &Accesses::stores,
                     *store))
            return false;
        } else if (const auto *copy = llvm::dyn_cast<llvm::MemCpyInst>(user)) {
          if (!copies(*copy, variable))
            return false;
          for (Slot &slot : variable.slots)
            (base_of(copy->getRawDest()).first == &a ? slot.accesses.stores
                                                     : slot.accesses.loads)
                .push_back(copy);
        } else if (const auto *call = llvm::dyn_cast<llvm::IntrinsicInst>(user);
                   call && call->isLifetimeStartOrEnd()) {
          if (pointer != &a)
            return false;
          for (Slot &slot : variable.slots)
            slot.accesses.lifetimes.push_back(call);
        } else if (tests_null(*user) ||
                   (call &&
                    call->getIntrinsicID() == llvm::Intrinsic::objectsize)) {
          continue;
        } else if (const auto *number =
                       llvm::dyn_cast<llvm::PtrToIntInst>(user)) {
          if (!llvm::all_of(number->users(), [&](const llvm::User *test) {
                return low_bits(*test).has_value();
              }))
            return false;
        } else {
          return false;
        }
      }
    }
    return true;
  }

  /// Whether it copies the whole of one variable to another one with the same
  /// fields.
  bool copies(const llvm::MemCpyInst &copy,
              const ClassVariable &variable) const {
    const auto *length = constant(copy.getLength());
    const auto to = base_of(copy.getRawDest()),
               from = base_of(copy.getRawSource());
    if (!length || copy.isVolatile() || !to.first || !from.first ||
        to.first == from.first || to.second || from.second)
      return false;
    const auto a = fields_of(*to.first), b = fields_of(*from.first);
    const uint64_t bits = length->getZExtValue() * 8;
    return a && b && a->layout() == b->layout() && bits <= a->size &&
           bits <= b->size &&
           variable.slots.back().offset + variable.slots.back().width <= bits;
  }

  /// No variable is at the null address.
  static bool tests_null(const llvm::Value &value) {
    const auto *compare = llvm::dyn_cast<llvm::ICmpInst>(&value);
    return compare && compare->isEquality() &&
           llvm::isa<llvm::ConstantPointerNull>(compare->getOperand(1));
  }

  /// The value of `address & mask`, if the variable's alignment decides it.
  std::optional<llvm::APInt> low_bits(const llvm::Value &value) const {
    const auto *masked = llvm::dyn_cast<llvm::BinaryOperator>(&value);
    if (!masked || masked->getOpcode() != llvm::Instruction::And)
      return std::nullopt;
    const auto *number =
        llvm::dyn_cast<llvm::PtrToIntInst>(masked->getOperand(0));
    const llvm::ConstantInt *mask = constant(masked->getOperand(1));
    if (!number || !mask)
      return std::nullopt;
    const auto [a, offset] = base_of(number->getPointerOperand());
    if (!a || mask->getValue().uge(a->getAlign().value()))
      return std::nullopt;
    return mask->getValue() &
           llvm::APInt(mask->getBitWidth(), offset / 8, false, true);
  }

  /// The value of Clang's test whether a field lies inside its variable and is
  /// aligned. Nothing for all other values.
  std::optional<llvm::APInt> known_value(const llvm::Value &value) {
    const auto truth = [](bool b) { return llvm::APInt(1, b); };
    if (const auto *masked = llvm::dyn_cast<llvm::BinaryOperator>(&value);
        masked && masked->getOpcode() == llvm::Instruction::And) {
      if (!masked->getType()->isIntegerTy(1)) {
        const auto *number =
            llvm::dyn_cast<llvm::PtrToIntInst>(masked->getOperand(0));
        return number && place_of(number->getPointerOperand()) ? low_bits(value)
                                                               : std::nullopt;
      }
      const auto a = known_value(*masked->getOperand(0)),
                 b = known_value(*masked->getOperand(1));
      return a && b ? std::optional(*a & *b) : std::nullopt;
    }
    if (const auto *call = llvm::dyn_cast<llvm::IntrinsicInst>(&value);
        call && call->getIntrinsicID() == llvm::Intrinsic::objectsize) {
      const auto at = place_of(call->getArgOperand(0));
      if (!at)
        return std::nullopt;
      return llvm::APInt(call->getType()->getIntegerBitWidth(),
                         (at->variable->size - at->offset) / 8);
    }
    if (const auto *compare = llvm::dyn_cast<llvm::ICmpInst>(&value)) {
      if (tests_null(value))
        return place_of(compare->getOperand(0))
                   ? std::optional(truth(compare->getPredicate() ==
                                         llvm::CmpInst::ICMP_NE))
                   : std::nullopt;
      const llvm::ConstantInt *with = constant(compare->getOperand(1));
      const auto left = with && !constant(compare->getOperand(0))
                            ? known_value(*compare->getOperand(0))
                            : std::nullopt;
      if (left)
        return truth(llvm::ICmpInst::compare(*left, with->getValue(),
                                             compare->getPredicate()));
    }
    return std::nullopt;
  }

  /// Whether it only computes or tests the address of a field.
  bool about_place(const llvm::Instruction &i) {
    if (llvm::isa<llvm::GetElementPtrInst>(i))
      return place_of(&i).has_value();
    if (const auto *number = llvm::dyn_cast<llvm::PtrToIntInst>(&i))
      return place_of(number->getPointerOperand()).has_value();
    return known_value(i).has_value();
  }

  static std::vector<Part> parts_of(const std::string &name,
                                    const SmallClass &small) {
    std::vector<Part> all;
    for (const SmallClass::Field &field : small.fields) {
      ir::Expr value = variable(name);
      const auto part = [&](const std::string &of) {
        value = apply(ir::OP_FIELD, {std::move(value)});
        value.set_name(of);
      };
      for (const SmallClass::Within &within : field.within)
        part(within.name);
      part(field.name);
      if (field.truth)
        value = apply(ir::OP_ITE, {std::move(value), bits(field.width, 1),
                                   bits(field.width, 0)});
      all.push_back(
          {field.offset, field.width, field.pointer, std::move(value)});
    }
    return all;
  }

  /// The bits of a value that go into a field.
  ir::Expr bits_of(const llvm::Value &value, uint64_t offset, uint64_t width,
                   bool pointer, const llvm::Instruction &user) {
    if (const auto known = parts.find(&value); known != parts.end()) {
      for (const Part &part : known->second)
        if (part.offset == offset && part.width == width &&
            part.pointer == pointer)
          return part.value;
    } else if (value.getType()->isPointerTy()) {
      if (pointer && offset == 0 && width == 64)
        return operand(value, user);
    } else if (pointer) {
      // Only a gap is left.
    } else if (value.getType()->isIntegerTy() &&
               !value.getType()->isIntegerTy(1) &&
               offset + width <= value.getType()->getIntegerBitWidth()) {
      if (width == value.getType()->getIntegerBitWidth())
        return operand(value, user);
      return apply(ir::OP_EXTRACT, {operand(value, user)},
                   {static_cast<uint32_t>(offset + width - 1),
                    static_cast<uint32_t>(offset)});
    }
    gap("cpp.class-value", "it takes the bytes of a class apart", source(user));
    return {};
  }

  /// A class as Core's record, from the integer that Clang passes.
  ir::Expr whole(const llvm::Value &value, const SmallClass &small,
                 const llvm::Instruction &user) {
    size_t next = 0;
    return whole(value, small, small.type, 0, next, user);
  }

  /// The same for one that is so many classes deep inside of it, and whose
  /// first field is the next one.
  ir::Expr whole(const llvm::Value &value, const SmallClass &small,
                 const std::string &type, size_t depth, size_t &next,
                 const llvm::Instruction &user) {
    ir::Expr made;
    made.set_op(ir::OP_RECORD);
    made.set_name(type);
    const std::vector<SmallClass::Within> path = small.fields[next].within;
    const auto here = [&](const SmallClass::Field &field) {
      return field.within.size() >= depth &&
             std::equal(path.begin(), path.begin() + static_cast<long>(depth),
                        field.within.begin(), [](const auto &a, const auto &b) {
                          return a.name == b.name;
                        });
    };
    while (next < small.fields.size() && here(small.fields[next])) {
      const SmallClass::Field &field = small.fields[next];
      if (field.within.size() > depth) {
        made.add_fields(field.within[depth].name);
        *made.add_args() = whole(value, small, field.within[depth].type,
                                 depth + 1, next, user);
        continue;
      }
      ++next;
      ir::Expr held =
          bits_of(value, field.offset, field.width, field.pointer, user);
      if (field.truth) {
        // Clang only tests this where the field is used as a `bool`.
        check(apply(ir::OP_ULE, {held, bits(field.width, 1)}),
              "cpp.invalid-value", source(user));
        held = apply(ir::OP_NE, {std::move(held), bits(field.width, 0)});
      }
      made.add_fields(field.name);
      *made.add_args() = std::move(held);
    }
    return made;
  }

  void declare_fields(const llvm::AllocaInst &a, uint32_t where) {
    ClassVariable &variable = *class_variable(&a);
    for (size_t n = 0; n < variable.slots.size(); ++n) {
      Slot &slot = variable.slots[n];
      slot.name = beside(a, std::to_string(n).c_str());
      ir::Type type;
      type.set_bv(static_cast<uint32_t>(slot.width));
      declare(slot.name, type);
      if (slot.accesses.loads.empty() || always_written(slot.accesses))
        continue;
      ir::Type truth;
      truth.mutable_bool_();
      slot.flag = beside(a, (std::to_string(n) + ".initialized").c_str());
      declare(slot.flag, truth);
      // As in `local`.
      assign(slot.name, bits(static_cast<unsigned>(slot.width), 0), where);
      assign(slot.flag, boolean(false), where);
    }
  }

  /// The class that a value carries, if it is given to a function or returned.
  /// That interprets nothing.
  const SmallClass *passed_on(const llvm::Value &value) {
    for (const llvm::User *user : value.users()) {
      if (llvm::isa<llvm::ZExtInst>(user)) {
        if (const SmallClass *found = passed_on(*user))
          return found;
        continue;
      }
      if (llvm::isa<llvm::ReturnInst>(user) && result.info.small_result)
        return &*result.info.small_result;
      const auto *call = llvm::dyn_cast<llvm::CallInst>(user);
      const llvm::Function *callee = call ? call->getCalledFunction() : nullptr;
      const auto info =
          callee ? infos.find(callee->getName().str()) : infos.end();
      if (info == infos.end())
        continue;
      for (unsigned n = 0; n < call->arg_size(); ++n)
        if (call->getArgOperand(n) == &value)
          if (const SmallClass *found = small_parameter(info->second, n))
            return found;
    }
    return nullptr;
  }

  void may_be_unset(const llvm::Instruction &i) {
    gap("cpp.class-value",
        "it copies a class that may have a field without a value", source(i));
  }

  void load_fields(const llvm::LoadInst &i, const Place &at) {
    const uint64_t width = i.getType()->getIntegerBitWidth();
    if (const Slot *slot = at.variable->exactly(at.offset, width)) {
      if (!slot->flag.empty()) {
        if (passed_on(i))
          return may_be_unset(i);
        check(variable(slot->flag), "cpp.uninitialized-read", source(i));
      }
      return define(i, variable(slot->name));
    }
    // Copied, since the variable can change before the value is used.
    std::vector<Part> all;
    const auto fields = at.variable->inside(at.offset, width);
    for (size_t n = 0; n < fields->size(); ++n) {
      const Slot &slot = *(*fields)[n];
      if (!slot.flag.empty())
        return may_be_unset(i);
      const std::string name = beside(i, std::to_string(n).c_str());
      ir::Type type;
      type.set_bv(static_cast<uint32_t>(slot.width));
      declare(name, type);
      assign(name, variable(slot.name), source(i));
      all.push_back(
          {slot.offset - at.offset, slot.width, false, variable(name)});
    }
    parts[&i] = std::move(all);
  }

  void store_fields(const llvm::StoreInst &i, const Place &at) {
    const llvm::Value &value = *i.getValueOperand();
    const auto fields =
        at.variable->inside(at.offset, value.getType()->getIntegerBitWidth());
    for (const Slot *slot : *fields) {
      assign(slot->name,
             bits_of(value, slot->offset - at.offset, slot->width, false, i),
             source(i));
      if (!slot->flag.empty())
        assign(slot->flag, boolean(true), source(i));
    }
  }

  void copy_fields(const llvm::MemCpyInst &i, const ClassVariable &to,
                   const ClassVariable &from) {
    for (size_t n = 0; n < to.slots.size(); ++n) {
      if (!from.slots[n].flag.empty())
        return may_be_unset(i);
      assign(to.slots[n].name, variable(from.slots[n].name), source(i));
      if (!to.slots[n].flag.empty())
        assign(to.slots[n].flag, boolean(true), source(i));
    }
  }

  /// A conversion that keeps the fields: Clang's way from the width of a class
  /// to that of a register, and back.
  bool resized(const llvm::CastInst &i) {
    if (llvm::isa<llvm::TruncInst, llvm::ZExtInst>(i)) {
      if (only_carried(i))
        return true; // whoever takes the class copies it from memory
      if (const auto known = carried.find(i.getOperand(0));
          known != carried.end() &&
          known->second.second * 8 <= i.getType()->getIntegerBitWidth()) {
        carried[&i] = known->second;
        return true;
      }
    }
    const auto known = parts.find(i.getOperand(0));
    if (known == parts.end() || !llvm::isa<llvm::TruncInst, llvm::ZExtInst>(i))
      return false;
    const uint64_t width = i.getType()->getIntegerBitWidth();
    std::vector<Part> kept;
    for (const Part &part : known->second)
      if (part.offset + part.width <= width)
        kept.push_back(part);
    parts[&i] = std::move(kept);
    return true;
  }

  // Classes in registers that are more than their fields. Clang moves them
  // there from memory just before a call or `return`, and back right behind it.
  // Core passes a pointer to the memory instead, so nothing looks at the bytes.

  /// Whether a value is only read to pass such a class on.
  bool only_carried(const llvm::Value &value) const {
    if (!llvm::isa<llvm::LoadInst, llvm::TruncInst, llvm::ZExtInst>(value) ||
        value.use_empty())
      return false;
    if (const auto *cast = llvm::dyn_cast<llvm::CastInst>(&value);
        cast && !llvm::isa<llvm::LoadInst>(cast->getOperand(0)))
      return false;
    return llvm::all_of(value.uses(), [&](const llvm::Use &use) {
      const llvm::User *user = use.getUser();
      if (llvm::isa<llvm::ReturnInst>(user))
        return result.info.carried_result.has_value();
      if (llvm::isa<llvm::TruncInst, llvm::ZExtInst>(user))
        return only_carried(*user);
      const auto *call = llvm::dyn_cast<llvm::CallInst>(user);
      if (!call || !call->isArgOperand(&use) || !call->getCalledFunction())
        return false;
      const auto info = infos.find(call->getCalledFunction()->getName().str());
      const unsigned n = call->getArgOperandNo(&use);
      return info != infos.end() && n < info->second.parameters.size() &&
             info->second.parameters[n].carried;
    });
  }

  /// Whether such a class was just given to this function.
  bool is_carried(const llvm::Value &value) const {
    if (const auto *a = llvm::dyn_cast<llvm::Argument>(&value))
      return a->getArgNo() < result.info.parameters.size() &&
             result.info.parameters[a->getArgNo()].carried;
    if (const auto *cast = llvm::dyn_cast<llvm::CastInst>(&value))
      return is_carried(*cast->getOperand(0));
    const auto *call = llvm::dyn_cast<llvm::CallInst>(&value);
    const llvm::Function *callee = call ? call->getCalledFunction() : nullptr;
    const auto info =
        callee ? infos.find(callee->getName().str()) : infos.end();
    return info != infos.end() && info->second.carried_result;
  }

  /// The memory that holds the class which a value was read from.
  std::optional<ir::Expr> carrier(const llvm::Value &value,
                                  const llvm::Instruction &user) {
    if (const auto known = carried.find(&value); known != carried.end())
      return known->second.first;
    const llvm::Value *from = &value;
    while (const auto *cast = llvm::dyn_cast<llvm::CastInst>(from))
      from = cast->getOperand(0);
    const auto *load = llvm::dyn_cast<llvm::LoadInst>(from);
    if (!load || !load->isSimple() || !only_carried(*load) ||
        load->getParent() != user.getParent())
      return std::nullopt;
    // It has to be the same by then.
    for (const llvm::Instruction *i = load->getNextNode(); i && i != &user;
         i = i->getNextNode())
      if (const auto *life = llvm::dyn_cast<llvm::LifetimeIntrinsic>(i);
          i->mayWriteToMemory() &&
          (!life ||
           base_of(load->getPointerOperand()).first == life->getArgOperand(0)))
        return std::nullopt;
    const uint32_t where = source(*load);
    check_access(*load->getPointerOperand(), 1, load->getAlign().value(), *load,
                 where);
    return operand(*load->getPointerOperand(), *load);
  }

  void copy_class(ir::Expr to, ir::Expr from, uint64_t bytes, uint32_t where) {
    for (const ir::Expr *p : {&to, &from})
      check(apply(ir::OP_IN_BOUNDS, {*p, bits(64, bytes)}), "cpp.out-of-bounds",
            where);
    ir::Copy &made = *statement(where).mutable_copy();
    *made.mutable_destination() = std::move(to);
    *made.mutable_source() = std::move(from);
    *made.mutable_count() = bits(64, bytes);
  }

  /// Memory for a class that has no variable in the source.
  ir::Expr room(const std::string &name, const ClassSize &size,
                uint32_t where) {
    ir::Type pointer;
    pointer.mutable_ptr();
    declare(name, pointer);
    ir::Alloc &made = *statement(where).mutable_alloc();
    made.set_target(name);
    *made.mutable_size() = bits(64, size.size);
    made.set_align(size.align);
    made.set_kind(ir::REGION_KIND_STACK);
    return variable(name);
  }

  // Memory. A variable whose address is used becomes memory of its own.

  struct Region {
    uint64_t size;
    /// Where its life begins, if that is not the start of the function.
    const llvm::Instruction *begin = nullptr;
  };

  /// Decides which variables become memory, and says why some cannot.
  void find_variables() {
    std::vector<const llvm::AllocaInst *> variables;
    std::vector<const llvm::MemCpyInst *> copied;
    for (const llvm::BasicBlock *block : reachable)
      for (const llvm::Instruction &i : *block)
        if (const auto *copy = llvm::dyn_cast<llvm::MemCpyInst>(&i))
          copied.push_back(copy);
    for (const llvm::BasicBlock &block : function)
      for (const llvm::Instruction &i : block)
        if (const auto *a = llvm::dyn_cast<llvm::AllocaInst>(&i))
          variables.push_back(a);
    // A copy is of fields or of memory, but not from one to the other.
    for (bool changed = true; changed;) {
      changed = false;
      for (const llvm::MemCpyInst *copy : copied) {
        const llvm::AllocaInst *to = base_of(copy->getRawDest()).first,
                               *from = base_of(copy->getRawSource()).first;
        if (!class_variable(to) == !class_variable(from))
          continue;
        class_variables[class_variable(to) ? to : from].reset();
        changed = true;
      }
    }
    for (const llvm::AllocaInst *a : variables)
      if (!is_simple(*a) && !class_variable(a))
        find_region(*a);
  }

  void find_region(const llvm::AllocaInst &a) {
    const auto found = source_names.find(&a);
    const std::string name =
        found == source_names.end() ? "a temporary" : "`" + found->second + "`";
    if (!a.isStaticAlloca() || a.isArrayAllocation())
      return gap("cpp.memory", "the size of " + name + " varies", source(a));
    const auto size = a.getAllocationSize(function.getDataLayout());
    if (!size || size->isScalable())
      return gap("cpp.memory", "the size of " + name + " varies", source(a));
    Region region{size->getFixedValue()};
    std::vector<const llvm::Instruction *> begins, ends;
    for (const llvm::User *user : a.users())
      if (const auto *i = llvm::dyn_cast<llvm::LifetimeIntrinsic>(user);
          i && reachable.contains(i->getParent()))
        (i->getIntrinsicID() == llvm::Intrinsic::lifetime_start ? begins : ends)
            .push_back(i);
    if (begins.empty() && ends.empty()) {
      until_return.push_back(&a);
    } else {
      const auto after = [&](const llvm::User *user) {
        const auto *i = llvm::cast<llvm::Instruction>(user);
        return i == begins.front() || !reachable.contains(i->getParent()) ||
               dominators.dominates(begins.front(), i);
      };
      if (begins.size() != 1 || !llvm::all_of(a.users(), after) ||
          reaches(*begins.front(), begins, ends))
        return gap("cpp.memory",
                   "the life of " + name + " begins in more than one place",
                   source(a));
      region.begin = begins.front();
    }
    regions.emplace(&a, region);
  }

  /// The start of a variable's life.
  void make(const llvm::AllocaInst &a, uint32_t where) {
    ir::Alloc &made = *statement(where).mutable_alloc();
    made.set_target(name_of(a));
    *made.mutable_size() = bits(64, regions.at(&a).size);
    made.set_align(a.getAlign().value());
    made.set_kind(ir::REGION_KIND_STACK);
  }

  /// The variable that some bytes are certainly inside of.
  const llvm::AllocaInst *inside(const llvm::Value &pointer,
                                 uint64_t bytes) const {
    const auto [a, offset] = base_of(&pointer);
    const auto found = regions.find(a);
    return found != regions.end() && bytes <= found->second.size &&
                   offset / 8 <= found->second.size - bytes
               ? a
               : nullptr;
  }

  ir::Expr not_null(const llvm::Value &pointer, const llvm::Instruction &user) {
    ir::Expr null;
    null.set_op(ir::OP_NULL_PTR);
    return apply(ir::OP_NE, {operand(pointer, user), std::move(null)});
  }

  void check_there(const llvm::Value &pointer, uint64_t bytes,
                   const llvm::Instruction &user, uint32_t where) {
    const llvm::AllocaInst *own = inside(pointer, bytes);
    if (!own || regions.at(own).begin)
      check(apply(ir::OP_LIVE, {operand(pointer, user)}), "cpp.lifetime",
            where);
    if (!own)
      check(apply(ir::OP_IN_BOUNDS, {operand(pointer, user), bits(64, bytes)}),
            "cpp.out-of-bounds", where);
  }

  void check_aligned(const llvm::Value &pointer, uint64_t by,
                     const llvm::Instruction &user, uint32_t where) {
    const auto [own, offset] = base_of(&pointer);
    if (by == 1 || (own && regions.contains(own) &&
                    own->getAlign().value() % by == 0 && offset / 8 % by == 0))
      return;
    check(apply(ir::OP_ALIGNED, {operand(pointer, user), bits(64, by)}),
          "cpp.misaligned", where);
  }

  void check_not_null(const llvm::Value &pointer, const llvm::Instruction &user,
                      uint32_t where) {
    if (!base_of(&pointer).first)
      check(not_null(pointer, user), "cpp.null-pointer", where);
  }

  /// What C++ asks of a pointer that is read or written through.
  void check_access(const llvm::Value &pointer, uint64_t bytes, uint64_t align,
                    const llvm::Instruction &user, uint32_t where) {
    check_not_null(pointer, user, where);
    check_there(pointer, bytes, user, where);
    check_aligned(pointer, align, user, where);
  }

  /// Clang's test that a pointer can be used for some type: it is not null, is
  /// aligned, and has enough bytes behind it.
  void use_of_pointer(const llvm::Value &condition, uint32_t where) {
    if (const auto known = known_value(condition); known && known->isOne())
      return;
    if (const llvm::ConstantInt *known = constant(&condition);
        known && known->isOne())
      return;
    if (const auto *both = llvm::dyn_cast<llvm::BinaryOperator>(&condition);
        both && both->getOpcode() == llvm::Instruction::And) {
      use_of_pointer(*both->getOperand(0), where);
      use_of_pointer(*both->getOperand(1), where);
      return;
    }
    if (const auto *compared = llvm::dyn_cast<llvm::ICmpInst>(&condition)) {
      const llvm::Value &left = *compared->getOperand(0);
      const llvm::ConstantInt *right = constant(compared->getOperand(1));
      const auto predicate = compared->getPredicate();
      if (predicate == llvm::CmpInst::ICMP_NE && tests_null(condition))
        return check_not_null(left, *compared, where);
      const auto *size = llvm::dyn_cast<llvm::IntrinsicInst>(&left);
      if (right && predicate == llvm::CmpInst::ICMP_UGE && size &&
          size->getIntrinsicID() == llvm::Intrinsic::objectsize)
        return check_there(*size->getArgOperand(0), right->getZExtValue(),
                           *compared, where);
      const auto *masked = llvm::dyn_cast<llvm::BinaryOperator>(&left);
      const auto *number =
          masked && masked->getOpcode() == llvm::Instruction::And
              ? llvm::dyn_cast<llvm::PtrToIntOperator>(masked->getOperand(0))
              : nullptr;
      const llvm::ConstantInt *mask =
          number ? constant(masked->getOperand(1)) : nullptr;
      if (right && right->isZero() && predicate == llvm::CmpInst::ICMP_EQ &&
          mask && mask->getValue().isMask())
        return check_aligned(*number->getPointerOperand(),
                             mask->getZExtValue() + 1, *compared, where);
    }
    gap("cpp.unsupported",
        "it needs a check of a pointer that is not translated yet", where);
  }

  /// Finds what is only computed for Clang's tests of pointers. These tests are
  /// recognized as a whole instead.
  void find_tests() {
    std::vector<const llvm::Value *> next;
    std::set<const llvm::Instruction *> endings;
    for (const llvm::BasicBlock *block : reachable)
      if (const auto found = guard(*block);
          found && (found->trap == type_trap || found->trap == offset_trap)) {
        endings.insert(block->getTerminator());
        next.push_back(found->condition);
      }
    while (!next.empty()) {
      const auto *i = llvm::dyn_cast<llvm::Instruction>(next.back());
      next.pop_back();
      const auto *call = i ? llvm::dyn_cast<llvm::IntrinsicInst>(i) : nullptr;
      const bool computes =
          i &&
          (llvm::isa<llvm::ICmpInst, llvm::BinaryOperator, llvm::PtrToIntInst,
                     llvm::ExtractValueInst, llvm::SelectInst>(i) ||
           (call && (llvm::isa<llvm::WithOverflowInst>(call) ||
                     call->getIntrinsicID() == llvm::Intrinsic::objectsize)));
      if (!computes || tests.contains(i) ||
          !llvm::all_of(i->users(), [&](const llvm::User *user) {
            const auto *by = llvm::dyn_cast<llvm::Instruction>(user);
            return by && (endings.contains(by) || tests.contains(by));
          }))
        continue;
      tests.insert(i);
      next.insert(next.end(), i->value_op_begin(), i->value_op_end());
    }
  }

  /// A pointer that is moved. It has to stay inside of what it points into, or
  /// just behind it, and no step on the way may overflow.
  void move(const llvm::GetElementPtrInst &i) {
    const uint32_t where = source(i);
    const llvm::DataLayout &layout = function.getDataLayout();
    llvm::SmallMapVector<llvm::Value *, llvm::APInt, 4> indexes;
    llvm::APInt fixed(64, 0);
    if (!i.getType()->isPointerTy() || layout.getIndexSizeInBits(0) != 64 ||
        !llvm::cast<llvm::GEPOperator>(i).collectOffset(layout, 64, indexes,
                                                        fixed))
      return unsupported(i);
    const llvm::Value &from = *i.getPointerOperand();
    if (indexes.empty() && fixed.isZero())
      return define(i, operand(from, i));

    const bool upward = i.hasNoUnsignedWrap();
    const bool several = indexes.size() + !fixed.isZero() > 1;
    std::optional<ir::Expr> by;
    if (!fixed.isZero())
      by = bits(fixed);
    for (const auto &[index, scale] : indexes) {
      if (!index->getType()->isIntegerTy(64) || !scale.isStrictlyPositive())
        return unsupported(i);
      ir::Expr moved = operand(*index, i);
      if (!scale.isOne()) {
        const auto fits = [&](ir::Op overflows) {
          check(apply(ir::OP_NOT, {apply(overflows, {moved, bits(scale)})}),
                "cpp.pointer-range", where);
        };
        fits(ir::OP_SMUL_OVERFLOWS);
        if (upward)
          fits(ir::OP_UMUL_OVERFLOWS);
        moved = apply(ir::OP_BVMUL, {moved, bits(scale)});
      }
      if (several && upward)
        check(apply(ir::OP_SLE, {bits(64, 0), moved}), "cpp.pointer-range",
              where);
      if (by)
        check(apply(ir::OP_NOT, {apply(ir::OP_SADD_OVERFLOWS, {*by, moved})}),
              "cpp.pointer-range", where);
      by = by ? apply(ir::OP_BVADD, {*by, moved}) : moved;
    }
    define(i, apply(ir::OP_PTR_ADD, {operand(from, i), *by}));
    if (inside(i, 0))
      return;
    const ir::Expr old = apply(ir::OP_OFFSET, {operand(from, i)}),
                   now = apply(ir::OP_OFFSET, {operand(i, i)});
    check(upward ? apply(ir::OP_ULE, {old, now})
                 : apply(ir::OP_ITE, {apply(ir::OP_SLE, {bits(64, 0), *by}),
                                      apply(ir::OP_ULE, {old, now}),
                                      apply(ir::OP_ULT, {now, old})}),
          "cpp.pointer-range", where);
    check(apply(ir::OP_IN_BOUNDS, {operand(i, i), bits(64, 0)}),
          "cpp.pointer-range", where);
  }

  /// The type of a value as memory holds it.
  std::optional<ir::Type> held(const llvm::Type &t,
                               const llvm::Instruction &i) {
    if (t.isIntegerTy() && t.getIntegerBitWidth() % 8) {
      unsupported(i);
      return std::nullopt;
    }
    return type(t, "a value", source(i));
  }

  void load_from(ir::Expr pointer, const ir::Type &type,
                 const std::string &target, uint64_t bytes, uint32_t where) {
    check(apply(ir::OP_INITIALIZED, {pointer, bits(64, bytes)}),
          "cpp.uninitialized-read", where);
    ir::Load &load = *statement(where).mutable_load();
    load.set_target(target);
    *load.mutable_type() = type;
    *load.mutable_pointer() = std::move(pointer);
  }

  /// A place some bits behind a pointer.
  ir::Expr behind(const llvm::Value &pointer, uint64_t offset,
                  const llvm::Instruction &user) {
    return offset ? apply(ir::OP_PTR_ADD,
                          {operand(pointer, user), bits(64, offset / 8)})
                  : operand(pointer, user);
  }

  void read(const llvm::LoadInst &i) {
    const uint32_t where = source(i);
    if (!i.isSimple())
      return gap("cpp.memory", "it reads volatile memory", where);
    if (i.hasMetadata(llvm::LLVMContext::MD_range))
      return unsupported(i);
    const llvm::Value &pointer = *i.getPointerOperand();
    const uint64_t bytes =
        function.getDataLayout().getTypeStoreSize(i.getType()).getFixedValue();
    const SmallClass *passed = passed_on(i);
    const bool a_class =
        i.getType()->isArrayTy() || (i.getType()->isIntegerTy() && passed);
    if (!a_class) {
      const auto t = held(*i.getType(), i);
      if (!t)
        return;
      check_access(pointer, bytes, i.getAlign().value(), i, where);
      declare(name_of(i), *t);
      return load_from(operand(pointer, i), *t, name_of(i), bytes, where);
    }
    // The fields one by one, since the bytes between them have no value.
    const llvm::AllocaInst *own = inside(pointer, bytes);
    auto fields = own ? fields_of(*own) : std::nullopt;
    uint64_t start = base_of(&pointer).second;
    if (!fields && passed) {
      start = 0;
      fields.emplace(ClassVariable{nullptr, passed->size, {}});
      for (const SmallClass::Field &field : passed->fields)
        fields->slots.push_back(
            {field.offset, field.width, field.pointer, {}, {}, {}});
    }
    const auto wanted =
        fields ? fields->inside(start, bytes * 8) : std::nullopt;
    if (!wanted || wanted->empty())
      return gap("cpp.class-value", "it passes on a class in memory", where);
    check_access(pointer, bytes, i.getAlign().value(), i, where);
    std::vector<Part> all;
    for (size_t n = 0; n < wanted->size(); ++n) {
      const Slot &slot = *(*wanted)[n];
      const std::string name = beside(i, std::to_string(n).c_str());
      ir::Type t;
      if (slot.pointer)
        t.mutable_ptr();
      else
        t.set_bv(static_cast<uint32_t>(slot.width));
      declare(name, t);
      load_from(behind(pointer, slot.offset - start, i), t, name,
                slot.width / 8, where);
      all.push_back(
          {slot.offset - start, slot.width, slot.pointer, variable(name)});
    }
    parts[&i] = std::move(all);
  }

  void write(const llvm::StoreInst &i) {
    const uint32_t where = source(i);
    if (!i.isSimple())
      return gap("cpp.memory", "it writes volatile memory", where);
    const llvm::Value &value = *i.getValueOperand(),
                      &pointer = *i.getPointerOperand();
    const uint64_t bytes = function.getDataLayout()
                               .getTypeStoreSize(value.getType())
                               .getFixedValue();
    if (writes_constant(pointer, where))
      return;
    const auto store = [&](ir::Expr to, ir::Type t, ir::Expr what) {
      ir::Store &s = *statement(where).mutable_store();
      *s.mutable_type() = std::move(t);
      *s.mutable_pointer() = std::move(to);
      *s.mutable_value() = std::move(what);
    };
    if (const auto known = carried.find(&value); known != carried.end()) {
      const auto &[from, size] = known->second;
      if (size > bytes)
        return gap("cpp.class-value", "it stores a part of a class", where);
      check_access(pointer, size, i.getAlign().value(), i, where);
      return copy_class(operand(pointer, i), from, size, where);
    }
    if (const auto known = parts.find(&value); known != parts.end()) {
      check_access(pointer, bytes, i.getAlign().value(), i, where);
      for (const Part &part : known->second) {
        ir::Type t;
        if (part.pointer)
          t.mutable_ptr();
        else
          t.set_bv(static_cast<uint32_t>(part.width));
        store(behind(pointer, part.offset, i), t, part.value);
      }
      return;
    }
    const auto t = held(*value.getType(), i);
    if (!t)
      return;
    check_access(pointer, bytes, i.getAlign().value(), i, where);
    store(operand(pointer, i), *t, operand(value, i));
  }

  static std::optional<ir::Order> order_of(llvm::AtomicOrdering order) {
    switch (order) {
    case llvm::AtomicOrdering::Monotonic:
      return ir::ORDER_RELAXED;
    case llvm::AtomicOrdering::Acquire:
      return ir::ORDER_ACQUIRE;
    case llvm::AtomicOrdering::Release:
      return ir::ORDER_RELEASE;
    case llvm::AtomicOrdering::AcquireRelease:
      return ir::ORDER_ACQ_REL;
    case llvm::AtomicOrdering::SequentiallyConsistent:
      return ir::ORDER_SEQ_CST;
    default:
      return std::nullopt;
    }
  }

  /// Reads or writes in one step. The engine decides which orders it can prove
  /// something about, since the order can depend on how a function is called.
  void atomic(const llvm::Instruction &i) {
    const uint32_t where = source(i);
    const auto no = [&](const char *what) { gap("cpp.atomic", what, where); };
    const auto *load = llvm::dyn_cast<llvm::LoadInst>(&i);
    const auto *store = llvm::dyn_cast<llvm::StoreInst>(&i);
    const auto *change = llvm::dyn_cast<llvm::AtomicRMWInst>(&i);
    const auto *compare = llvm::dyn_cast<llvm::AtomicCmpXchgInst>(&i);
    if (!load && !store && !change && !compare)
      return no("it uses a fence");
    if (i.isVolatile())
      return gap("cpp.memory", "it uses volatile memory", where);
    if (llvm::getAtomicSyncScopeID(&i) != llvm::SyncScope::System)
      return no("it uses an atomic operation that not all tasks can see");
    if (i.hasMetadata(llvm::LLVMContext::MD_range))
      return unsupported(i);

    const llvm::Value &pointer = load     ? *load->getPointerOperand()
                                 : store  ? *store->getPointerOperand()
                                 : change ? *change->getPointerOperand()
                                          : *compare->getPointerOperand();
    ir::Atomic made;
    std::vector<const llvm::Value *> args;
    llvm::Type *kind = i.getType();
    std::optional<ir::Order> order;
    uint64_t align = 0;
    if (load) {
      made.set_action(ir::ACTION_LOAD);
      order = order_of(load->getOrdering());
      align = load->getAlign().value();
    } else if (store) {
      made.set_action(ir::ACTION_STORE);
      order = order_of(store->getOrdering());
      align = store->getAlign().value();
      args = {store->getValueOperand()};
      kind = args[0]->getType();
    } else if (change) {
      switch (change->getOperation()) {
      case llvm::AtomicRMWInst::Xchg:
        made.set_action(ir::ACTION_EXCHANGE);
        break;
      case llvm::AtomicRMWInst::Add:
        made.set_action(ir::ACTION_ADD);
        break;
      case llvm::AtomicRMWInst::Or:
        made.set_action(ir::ACTION_OR);
        break;
      default:
        return no("it uses an atomic operation other than to load, store, "
                  "exchange, compare, add or set bits");
      }
      order = order_of(change->getOrdering());
      align = change->getAlign().value();
      args = {change->getValOperand()};
    } else {
      if (compare->isWeak())
        return no("it uses a comparison that can fail for no reason");
      made.set_action(ir::ACTION_COMPARE_EXCHANGE);
      order = order_of(compare->getSuccessOrdering());
      const auto failure = order_of(compare->getFailureOrdering());
      if (!failure)
        return unsupported(i);
      made.set_failure(*failure);
      align = compare->getAlign().value();
      args = {compare->getCompareOperand(), compare->getNewValOperand()};
      kind = args[0]->getType();
    }
    if (!order)
      return unsupported(i);
    if (compare && kind->isPointerTy())
      return no("it compares a pointer in an atomic operation");
    for (const llvm::Value *arg : args)
      if (carried.contains(arg) || parts.contains(arg))
        return no("it uses a class in an atomic operation");
    if (!kind->isIntegerTy() && !kind->isPointerTy())
      return no("it uses an atomic operation on something other than a number "
                "or pointer");
    const auto t = held(*kind, i);
    if (!t || (!load && writes_constant(pointer, where)))
      return;

    const uint64_t bytes =
        function.getDataLayout().getTypeStoreSize(kind).getFixedValue();
    check_access(pointer, bytes, align, i, where);
    if (!store)
      check(apply(ir::OP_INITIALIZED, {operand(pointer, i), bits(64, bytes)}),
            "cpp.uninitialized-read", where);
    made.set_order(*order);
    *made.mutable_type() = *t;
    *made.mutable_pointer() = operand(pointer, i);
    for (const llvm::Value *arg : args)
      *made.add_args() = operand(*arg, i);
    Overflow both;
    if (compare)
      both = {beside(i, "value"), beside(i, "overflow")};
    if (!store) {
      made.set_target(compare ? both.value : name_of(i));
      declare(made.target(), *t);
    }
    const ir::Expr expected = compare ? made.args(0) : ir::Expr();
    *statement(where).mutable_atomic() = std::move(made);
    if (compare) {
      ir::Type truth;
      truth.mutable_bool_();
      declare(both.overflow, truth);
      assign(both.overflow, apply(ir::OP_EQ, {variable(both.value), expected}),
             where);
      overflows[&i] = both;
    }
  }

  /// What is copied to itself stays as it is, but a copy to a place that it
  /// shares only some bytes with is undefined.
  void check_apart(const llvm::Value &to, const llvm::Value &from,
                   uint64_t bytes, const llvm::Instruction &user,
                   uint32_t where) {
    const auto *a = inside(to, bytes), *b = inside(from, bytes);
    if (a && b && a != b)
      return;
    const auto part = [&](ir::Op op, const llvm::Value &of) {
      return apply(op, {operand(of, user)});
    };
    const auto before = [&](const llvm::Value &first,
                            const llvm::Value &second) {
      return apply(ir::OP_ULE, {apply(ir::OP_BVADD, {part(ir::OP_OFFSET, first),
                                                     bits(64, bytes)}),
                                part(ir::OP_OFFSET, second)});
    };
    const auto either = [](ir::Expr x, ir::Expr y) {
      return apply(ir::OP_OR, {std::move(x), std::move(y)});
    };
    check(either(either(apply(ir::OP_NE, {part(ir::OP_REGION, to),
                                          part(ir::OP_REGION, from)}),
                        apply(ir::OP_EQ, {part(ir::OP_OFFSET, to),
                                          part(ir::OP_OFFSET, from)})),
                 either(before(to, from), before(from, to))),
          "cpp.overlapping-copy", where);
  }

  /// A copy of as many bytes as the program finds out. Where they are only
  /// matters if there are any.
  void copy_some(const llvm::MemCpyInst &i, uint32_t where) {
    const llvm::Value &to = *i.getRawDest(), &from = *i.getRawSource();
    if (writes_constant(to, where))
      return;
    const ir::Expr count = operand(*i.getLength(), i);
    const auto either = [](ir::Expr x, ir::Expr y) {
      return apply(ir::OP_OR, {std::move(x), std::move(y)});
    };
    const auto must = [&](ir::Expr holds, const char *id) {
      check(either(apply(ir::OP_EQ, {count, bits(64, 0)}), std::move(holds)),
            id, where);
    };
    const auto usable = [&](const llvm::Value &pointer, uint64_t align) {
      must(not_null(pointer, i), "cpp.null-pointer");
      must(apply(ir::OP_LIVE, {operand(pointer, i)}), "cpp.lifetime");
      must(apply(ir::OP_IN_BOUNDS, {operand(pointer, i), count}),
           "cpp.out-of-bounds");
      if (align > 1)
        must(apply(ir::OP_ALIGNED, {operand(pointer, i), bits(64, align)}),
             "cpp.misaligned");
    };
    usable(to, i.getDestAlign().valueOrOne().value());
    usable(from, i.getSourceAlign().valueOrOne().value());
    const auto part = [&](ir::Op op, const llvm::Value &of) {
      return apply(op, {operand(of, i)});
    };
    const auto before = [&](const llvm::Value &first,
                            const llvm::Value &second) {
      return apply(ir::OP_ULE,
                   {apply(ir::OP_BVADD, {part(ir::OP_OFFSET, first), count}),
                    part(ir::OP_OFFSET, second)});
    };
    must(either(either(apply(ir::OP_NE, {part(ir::OP_REGION, to),
                                         part(ir::OP_REGION, from)}),
                       apply(ir::OP_EQ, {part(ir::OP_OFFSET, to),
                                         part(ir::OP_OFFSET, from)})),
                either(before(to, from), before(from, to))),
         "cpp.overlapping-copy");
    ir::Copy &made = *statement(where).mutable_copy();
    *made.mutable_destination() = operand(to, i);
    *made.mutable_source() = operand(from, i);
    *made.mutable_count() = count;
  }

  /// A copy of an object, or of the bytes that the source asks for.
  void copy(const llvm::MemCpyInst &i) {
    const uint32_t where = source(i);
    const auto *length = constant(i.getLength());
    if (i.isVolatile() || !i.getLength()->getType()->isIntegerTy(64))
      return gap("cpp.memory", "it makes a volatile copy", where);
    if (!length)
      return copy_some(i, where);
    const uint64_t bytes = length->getZExtValue();
    const llvm::Value &to = *i.getRawDest(), &from = *i.getRawSource();
    if (!bytes || writes_constant(to, where))
      return;
    check_access(to, bytes, i.getDestAlign().valueOrOne().value(), i, where);
    check_access(from, bytes, i.getSourceAlign().valueOrOne().value(), i,
                 where);
    check_apart(to, from, bytes, i, where);
    ir::Copy &made = *statement(where).mutable_copy();
    *made.mutable_destination() = operand(to, i);
    *made.mutable_source() = operand(from, i);
    *made.mutable_count() = bits(64, bytes);
  }

  /// Bytes that are all set to one value, such as those of an object that
  /// starts out as zeros.
  void fill(const llvm::MemSetInst &i) {
    const uint32_t where = source(i);
    const auto *length = constant(i.getLength());
    if (!length || i.isVolatile())
      return gap("cpp.memory", "it fills a number of bytes that varies", where);
    const uint64_t bytes = length->getZExtValue();
    const llvm::Value &to = *i.getRawDest();
    if (!bytes || writes_constant(to, where))
      return;
    check_access(to, bytes, i.getDestAlign().valueOrOne().value(), i, where);
    ir::Fill &made = *statement(where).mutable_fill();
    *made.mutable_destination() = operand(to, i);
    *made.mutable_byte() = operand(*i.getValue(), i);
    *made.mutable_count() = bits(64, bytes);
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
    if (!callee->doesNotThrow() && function.doesNotThrow() && infos.exceptions)
      return gap("cpp.exception",
                 "it calls `" + info->second.name +
                     "`, which may throw, but may not throw itself",
                 where);
    signature->set_instance(info->second.instance);
    signature->set_symbol(info->second.symbol);
    result.callees.emplace(info->second.instance, *signature);

    std::vector<ir::Expr> args;
    for (unsigned n = 0; n < i.arg_size(); ++n) {
      const llvm::Value &arg = *i.getArgOperand(n);
      const SmallClass *small = small_parameter(info->second, n);
      if (const auto size = n < info->second.parameters.size()
                                ? info->second.parameters[n].carried
                                : std::nullopt) {
        const auto from = carrier(arg, i);
        if (!from)
          return gap("cpp.class-value", "it passes on the bytes of a class",
                     where);
        // As in C++, the function gets an object of its own.
        const ir::Expr copy =
            room(beside(i, ("copy" + std::to_string(n)).c_str()), *size, where);
        copy_class(copy, *from, size->data, where);
        args.push_back(copy);
        continue;
      }
      args.push_back(small ? whole(arg, *small, i) : operand(arg, i));
    }
    const auto &made_class = info->second.carried_result;
    if (made_class) {
      const ir::Expr there = room(beside(i, "result"), made_class->size, where);
      carried[&i] = {there, made_class->size.data};
      args.push_back(there);
    }
    const bool has_result = !i.getType()->isVoidTy() && !made_class;
    if (const auto &small = info->second.small_result) {
      declare(name_of(i), record(*small));
      parts[&i] = parts_of(name_of(i), *small);
    } else if (has_result && !declare_value(i)) {
      return;
    }
    ir::Call &made = *statement(where).mutable_call();
    if (has_result)
      made.set_target(name_of(i));
    made.set_direct(info->second.instance);
    result.call_numbers[{current->name(),
                         static_cast<uint32_t>(current->statements_size()) -
                             1}] = {block_number, instruction_number};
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
      if (const ClassVariable *variable = class_variable(a)) {
        for (const Slot &slot : variable->slots)
          if (!slot.flag.empty())
            assign(slot.flag, boolean(false), where);
        return;
      }
      if (a && regions.contains(a)) {
        if (&i == regions.at(a).begin)
          make(*a, where);
        else
          *statement(where).mutable_free() = variable(name_of(*a));
        return;
      }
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
    case Intrinsic::memcpy: {
      const auto &copy = cast<MemCpyInst>(i);
      const auto to = place_of(copy.getRawDest()),
                 from = place_of(copy.getRawSource());
      if (to && from)
        return copy_fields(copy, *to->variable, *from->variable);
      return this->copy(copy);
    }
    case Intrinsic::memset:
      return fill(cast<MemSetInst>(i));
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
  /// Where it is in the IR.
  uint32_t block_number = 0, instruction_number = 0;
  std::set<const llvm::BasicBlock *> reachable;
  std::set<std::string> taken;
  std::map<const llvm::Value *, std::string> value_names, source_names;
  std::set<const llvm::PHINode *> phi_types;
  /// The first block of each loop, with the loop's symbol.
  std::map<const llvm::BasicBlock *, std::string> loops;
  /// What is only computed for Clang's tests of pointers.
  std::set<const llvm::Instruction *> tests;
  /// The variables that are memory.
  std::map<const llvm::AllocaInst *, Region> regions;
  /// Those that live as long as the function runs.
  std::vector<const llvm::AllocaInst *> until_return;
  /// Whether a variable has a value, for those that are not always written.
  std::map<const llvm::AllocaInst *, std::string> flags;
  std::map<const llvm::Value *, Overflow> overflows;
  std::map<const llvm::AllocaInst *, std::optional<ClassVariable>>
      class_variables;
  /// The fields inside an integer that carries a class. Its other bits have no
  /// defined value.
  std::map<const llvm::Value *, std::vector<Part>> parts;
  /// The memory and size of a class that is more than its fields.
  std::map<const llvm::Value *, std::pair<ir::Expr, uint64_t>> carried;
  /// The constants that it uses, with their names in the package.
  std::map<const llvm::GlobalVariable *, std::string> constants;
  /// The parameter for a result of that kind.
  std::string result_name = "result";
};

} // namespace

namespace {

llvm::SmallString<256> path_of(const llvm::DIFile *file) {
  llvm::SmallString<256> path(file->getFilename());
  if (!llvm::sys::path::is_absolute(path)) {
    path = file->getDirectory();
    llvm::sys::path::append(path, file->getFilename());
  }
  llvm::sys::path::remove_dots(path, true);
  return path;
}

} // namespace

std::string SourceMap::name(const llvm::DIFile *file) const {
  return files.name(path_of(file).str());
}

uint32_t SourceMap::add(const llvm::DIFile *file, unsigned line,
                        unsigned column, bool synthesized) {
  const llvm::SmallString<256> path = path_of(file);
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
                             const FunctionInfos &infos, SourceMap &sources,
                             ir::View view) {
  return Translator(function, infos, sources)
      .run(infos.at(function.getName().str()), view);
}

} // namespace stemma
