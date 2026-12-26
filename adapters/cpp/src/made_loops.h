#pragma once

#include <llvm/IR/DebugInfoMetadata.h>
#include <llvm/IR/Function.h>

namespace stemma {

/// The start of a loop in the source, which Clang notes at a jump back.
const llvm::DILocation *noted_loop(const llvm::Instruction &jump);

/// Clang makes the elements of an array one by one, in a loop that the source
/// does not have, so nobody could say what it keeps. This writes such a loop
/// out if it runs a constant number of times. A loop made with `goto` that does
/// so looks the same, and is written out as well.
void write_out_made_loops(llvm::Function &function);

} // namespace stemma
