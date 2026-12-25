#pragma once

#include <array>
#include <cstdint>
#include <map>
#include <optional>
#include <vector>

#include <llvm/IR/Module.h>
#include <llvm/IR/ModuleSlotTracker.h>

namespace stemma {

using CodeHash = std::array<uint8_t, 32>;

/// Identifies the code of functions as Clang first makes it, before any
/// optimization. Names of values and debug information do not count, so a build
/// with `-g` has the same hashes as one without. Everything else does: types,
/// flags, attributes, metadata, and the contents of constants that the code
/// refers to.
///
/// It works on copies, which are in the module as long as this exists.
class CodeHasher {
public:
  explicit CodeHasher(llvm::Module &module) : module(module), slots(&module) {}
  CodeHasher(const CodeHasher &) = delete;
  CodeHasher &operator=(const CodeHasher &) = delete;
  ~CodeHasher();

  /// Nothing for a function without code, and for one that holds something
  /// this cannot tell apart. Such a function is never optimized.
  std::optional<CodeHash> hash(llvm::Function &function);

private:
  llvm::Module &module;
  llvm::ModuleSlotTracker slots;
  std::vector<llvm::Function *> copies;
};

} // namespace stemma
