#include "apply.h"

#include <map>
#include <optional>
#include <set>

#include <llvm/ADT/STLExtras.h>
#include <llvm/ADT/StringExtras.h>
#include <llvm/IR/IRBuilder.h>
#include <llvm/IR/Instructions.h>
#include <llvm/Support/ErrorHandling.h>
#include <llvm/Support/SHA256.h>
#include <llvm/Transforms/Utils/Cloning.h>

#include "code_hash.h"

namespace stemma {

namespace {

namespace fs = facts::v1;

std::string bytes(const CodeHash &hash) { return {hash.begin(), hash.end()}; }

llvm::BasicBlock *block_at(llvm::Function &function, uint32_t number) {
  return number < function.size() ? &*std::next(function.begin(), number)
                                  : nullptr;
}

/// A name that says what is in it, so that every file makes the same copy
/// under the same name.
std::string name_of(const fs::Facts &facts, const fs::Copy &copy) {
  std::string content = facts.code(copy.code() - 1).build_hash();
  for (const fs::Never &never : copy.never())
    content += "never " + std::to_string(never.block_number()) + " " +
               std::to_string(never.value()) + "\n";
  for (const fs::Call &call : copy.calls())
    content += "call " + std::to_string(call.block_number()) + " " +
               std::to_string(call.instruction_number()) + " " +
               facts.copies(call.copy() - 1).name() + "\n";
  const auto hash = llvm::SHA256::hash(llvm::arrayRefFromStringRef(content));
  return facts.code(copy.code() - 1).name() + ".stemma." +
         llvm::toHex(llvm::ArrayRef(hash).take_front(8), /*LowerCase=*/true);
}

class Application {
public:
  Application(llvm::Module &module, fs::Facts &facts, Mode mode)
      : module(module), facts(facts), mode(mode) {}

  Applied run() {
    find_code();
    std::vector<int> usable;
    std::set<int> wanted;
    for (int n = 0; n < facts.callers_size(); ++n) {
      const fs::Caller &caller = facts.callers(n);
      if (!code_name(caller.code()) || !there(caller.code()))
        continue; // another file has it
      if (const auto reason = unusable(caller)) {
        result.skipped.push_back({n, *reason});
        continue;
      }
      usable.push_back(n);
      for (const fs::Call &call : caller.calls())
        want(call.copy(), wanted);
    }
    // The originals are not changed before all copies are made.
    for (const int n : wanted)
      make(n);
    check(wanted);
    for (const int n : usable) {
      const fs::Caller &caller = facts.callers(n);
      if (llvm::all_of(caller.calls(), [&](const fs::Call &call) {
            return copies.contains(static_cast<int>(call.copy()) - 1);
          }))
        result.callers.push_back(n);
      else
        result.skipped.push_back({n, "a copy came out differently"});
    }
    drop_unused();
    if (mode == Mode::Audit)
      for (const auto &[n, copy] : copies)
        set_traps(facts.copies(n), *copy);
    for (const int n : result.callers)
      redirect(*facts.mutable_callers(n));
    for (const auto &[n, copy] : copies)
      result.copies.push_back(n);
    return std::move(result);
  }

private:
  const std::string *code_name(uint32_t index) const {
    if (index < 1 || static_cast<int>(index) > facts.code_size() ||
        facts.code(static_cast<int>(index) - 1).name().empty())
      return nullptr;
    return &facts.code(static_cast<int>(index) - 1).name();
  }

  llvm::Function *there(uint32_t index) const {
    llvm::Function *found = module.getFunction(*code_name(index));
    return found && !found->isDeclaration() ? found : nullptr;
  }

  void find_code() {
    CodeHasher hasher(module);
    for (int n = 0; n < facts.code_size(); ++n) {
      if (!code_name(n + 1))
        continue;
      llvm::Function *found = there(n + 1);
      // The linker could put something else in the place of a weak function.
      if (!found || found->isInterposable())
        continue;
      if (const auto hash = hasher.hash(*found);
          hash && bytes(*hash) == facts.code(n).build_hash())
        originals[n] = found;
    }
  }

  std::optional<std::string> unusable(const fs::Caller &caller) const {
    if (!llvm::is_contained(caller.relies_on(), caller.code()))
      return "it does not rely on its own code";
    for (const uint32_t index : caller.relies_on())
      if (!originals.contains(static_cast<int>(index) - 1))
        return (code_name(index) ? *code_name(index) : "a function") +
               " is not the code that was proved";
    return std::nullopt;
  }

  void want(uint32_t index, std::set<int> &wanted) const {
    const int n = static_cast<int>(index) - 1;
    if (n < 0 || n >= facts.copies_size() || !wanted.insert(n).second)
      return;
    for (const fs::Call &call : facts.copies(n).calls())
      if (static_cast<int>(call.copy()) - 1 < n)
        want(call.copy(), wanted);
  }

  /// Makes a copy, if everything is where the facts say.
  void make(int n) {
    fs::Copy &copy = *facts.mutable_copies(n);
    const auto original = originals.find(static_cast<int>(copy.code()) - 1);
    if (original == originals.end())
      return;
    std::vector<std::pair<uint32_t, llvm::Function *>> targets;
    for (const fs::Call &call : copy.calls()) {
      const auto target = copies.find(static_cast<int>(call.copy()) - 1);
      if (target == copies.end() ||
          !can_redirect(*original->second, call, *target->second))
        return;
    }
    for (const fs::Never &never : copy.never())
      if (!branch(*original->second, never.block_number()))
        return;
    if (mode == Mode::Fill)
      copy.set_name(name_of(facts, copy));
    if (copy.name().empty() || module.getNamedValue(copy.name()))
      return;

    llvm::ValueToValueMapTy same;
    llvm::Function *made = llvm::CloneFunction(original->second, same);
    made->setName(copy.name());
    made->setComdat(nullptr);
    made->setVisibility(llvm::GlobalValue::DefaultVisibility);
    made->setLinkage(llvm::GlobalValue::InternalLinkage);
    made->setDSOLocal(true);
    for (const fs::Call &call : copy.calls())
      call_at(*made, call.block_number(), call.instruction_number())
          ->setCalledFunction(copies.at(static_cast<int>(call.copy()) - 1));
    for (const fs::Never &never : copy.never()) {
      llvm::CondBrInst *decided = branch(*made, never.block_number());
      conditions[decided] = decided->getCondition();
      decided->setCondition(
          llvm::ConstantInt::getBool(module.getContext(), !never.value()));
    }
    copies[n] = made;
  }

  /// Leaves out the copies that are not the ones that were proved equivalent.
  void check(const std::set<int> &wanted) {
    std::set<int> wrong;
    {
      CodeHasher hasher(module);
      for (const int n : wanted) {
        if (!copies.contains(n))
          continue;
        fs::Copy &copy = *facts.mutable_copies(n);
        const auto hash = hasher.hash(*copies.at(n));
        if (mode == Mode::Fill && hash)
          copy.set_build_hash(bytes(*hash));
        if (!hash || copy.build_hash() != bytes(*hash) ||
            llvm::any_of(copy.calls(), [&](const fs::Call &call) {
              return wrong.contains(static_cast<int>(call.copy()) - 1);
            }))
          wrong.insert(n);
      }
    }
    // The last ones first, since they call the others.
    for (const int n : llvm::reverse(wrong)) {
      copies.at(n)->eraseFromParent();
      copies.erase(n);
    }
  }

  void drop_unused() {
    std::set<int> used;
    for (const int n : result.callers)
      for (const fs::Call &call : facts.callers(n).calls())
        want(call.copy(), used);
    std::vector<int> unused;
    for (const auto &[n, copy] : copies)
      if (!used.contains(n))
        unused.push_back(n);
    for (const int n : llvm::reverse(unused)) {
      copies.at(n)->eraseFromParent();
      copies.erase(n);
    }
  }

  void set_traps(const fs::Copy &copy, llvm::Function &made) {
    // The blocks are added at the end, so the numbers stay as they are.
    for (const fs::Never &never : copy.never()) {
      llvm::CondBrInst *decided = branch(made, never.block_number());
      auto *trap =
          llvm::BasicBlock::Create(module.getContext(), "stemma.trap", &made);
      llvm::IRBuilder<> builder(trap);
      builder.SetCurrentDebugLocation(decided->getDebugLoc());
      builder.CreateIntrinsic(llvm::Intrinsic::trap, {});
      builder.CreateUnreachable();
      const unsigned gone = never.value() ? 0 : 1;
      decided->getSuccessor(gone)->removePredecessor(decided->getParent(),
                                                     /*KeepOneInputPHIs=*/true);
      decided->setSuccessor(gone, trap);
      decided->setCondition(conditions.at(decided));
    }
  }

  void redirect(fs::Caller &caller) {
    llvm::Function &function =
        *originals.at(static_cast<int>(caller.code()) - 1);
    for (const fs::Call &call : caller.calls()) {
      llvm::Function &target = *copies.at(static_cast<int>(call.copy()) - 1);
      if (!can_redirect(function, call, target))
        llvm::report_fatal_error("stemma: a call is not where the facts say");
      call_at(function, call.block_number(), call.instruction_number())
          ->setCalledFunction(&target);
    }
    CodeHasher hasher(module);
    const auto hash = hasher.hash(function);
    if (mode == Mode::Fill && hash)
      caller.set_changed_hash(bytes(*hash));
    // It is too late to leave it as it was.
    if (!hash || caller.changed_hash() != bytes(*hash))
      llvm::report_fatal_error("stemma: a caller came out differently");
  }

  static llvm::CondBrInst *branch(llvm::Function &function, uint32_t block) {
    llvm::BasicBlock *found = block_at(function, block);
    auto *end = found ? llvm::dyn_cast<llvm::CondBrInst>(found->getTerminator())
                      : nullptr;
    return end && end->getSuccessor(0) != end->getSuccessor(1) ? end : nullptr;
  }

  /// Whether a call is there, and is one of what the target is a copy of.
  bool can_redirect(llvm::Function &function, const fs::Call &call,
                    const llvm::Function &target) const {
    const int copied = static_cast<int>(
        facts.copies(static_cast<int>(call.copy()) - 1).code());
    const auto original = originals.find(copied - 1);
    const llvm::CallInst *found =
        call_at(function, call.block_number(), call.instruction_number());
    return found && original != originals.end() &&
           found->getCalledFunction() == original->second &&
           found->getFunctionType() == target.getFunctionType();
  }

  llvm::Module &module;
  fs::Facts &facts;
  const Mode mode;
  /// By their number in the file. Only those with the code that was proved.
  std::map<int, llvm::Function *> originals;
  std::map<int, llvm::Function *> copies;
  std::map<const llvm::CondBrInst *, llvm::Value *> conditions;
  Applied result;
};

} // namespace

llvm::CallInst *call_at(llvm::Function &function, uint32_t block,
                        uint32_t instruction) {
  llvm::BasicBlock *found = block_at(function, block);
  if (!found || instruction >= found->size())
    return nullptr;
  return llvm::dyn_cast<llvm::CallInst>(
      &*std::next(found->begin(), instruction));
}

Applied apply(llvm::Module &module, fs::Facts &facts, Mode mode) {
  return Application(module, facts, mode).run();
}

} // namespace stemma
