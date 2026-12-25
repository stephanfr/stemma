#pragma once

#include <functional>
#include <string>
#include <vector>

#include <llvm/IR/Module.h>

#include "facts.pb.h"

namespace stemma {

struct Applied {
  /// Indexes into the facts file, from 0.
  std::vector<int> callers, copies;
  struct Skipped {
    int caller;
    std::string reason;
  };
  /// Callers that the module has code for, but not the code that was proved.
  std::vector<Skipped> skipped;
};

enum class Mode {
  /// Notes the names and hashes of what is made. Only the adapter does this.
  Fill,
  /// Makes only what has those hashes.
  Build,
  /// The same, but every way that was removed is a trap instead.
  Audit,
};

/// Redirects calls to copies in which branches are decided. The module must be
/// as Clang first makes it. Where anything is not as the facts say, the code
/// stays as it is.
Applied apply(llvm::Module &module, facts::v1::Facts &facts, Mode mode);

/// Null if the block or instruction is not a call that can be redirected.
llvm::CallInst *call_at(llvm::Function &function, uint32_t block,
                        uint32_t instruction);

} // namespace stemma
