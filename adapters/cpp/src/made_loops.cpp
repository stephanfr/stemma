#include "made_loops.h"

#include <llvm/ADT/STLExtras.h>
#include <llvm/Analysis/AssumptionCache.h>
#include <llvm/Analysis/LoopInfo.h>
#include <llvm/Analysis/OptimizationRemarkEmitter.h>
#include <llvm/Analysis/ScalarEvolution.h>
#include <llvm/Analysis/TargetLibraryInfo.h>
#include <llvm/Analysis/TargetTransformInfo.h>
#include <llvm/IR/Dominators.h>
#include <llvm/IR/Module.h>
#include <llvm/Transforms/Utils/LoopSimplify.h>
#include <llvm/Transforms/Utils/LoopUtils.h>
#include <llvm/Transforms/Utils/UnrollLoop.h>

namespace stemma {

namespace {

/// More would make functions that are too large to prove anything about.
constexpr unsigned most_times = 64, most_blocks = 1024;

bool is_in_source(const llvm::Loop &loop) {
  llvm::SmallVector<llvm::BasicBlock *, 4> ends;
  loop.getLoopLatches(ends);
  return llvm::any_of(ends, [](const llvm::BasicBlock *end) {
    return noted_loop(*end->getTerminator());
  });
}

/// Writes out one loop, and says whether there was one.
bool write_out_one(llvm::Function &function) {
  llvm::DominatorTree dominators(function);
  llvm::LoopInfo loops(dominators);
  if (loops.empty())
    return false;
  llvm::AssumptionCache assumptions(function);
  const llvm::TargetLibraryInfoImpl library(
      function.getParent()->getTargetTriple());
  llvm::TargetLibraryInfo functions(library);
  llvm::ScalarEvolution evolution(function, functions, assumptions, dominators,
                                  loops);
  const llvm::TargetTransformInfo target(function.getDataLayout());
  llvm::OptimizationRemarkEmitter remarks(&function);
  for (llvm::Loop *loop : loops.getLoopsInPreorder()) {
    if (!loop->isInnermost() || is_in_source(*loop))
      continue;
    const unsigned times = evolution.getSmallConstantTripCount(loop);
    if (!times || times > most_times ||
        times * loop->getNumBlocks() > most_blocks)
      continue;
    llvm::simplifyLoop(loop, &dominators, &loops, &evolution, &assumptions,
                       nullptr, false);
    llvm::formLCSSARecursively(*loop, dominators, &loops, &evolution);
    llvm::UnrollLoopOptions options{};
    options.Count = times;
    options.Force = true;
    if (llvm::UnrollLoop(loop, options, &loops, &evolution, &dominators,
                         &assumptions, &target, &remarks,
                         true) == llvm::LoopUnrollResult::FullyUnrolled)
      return true;
  }
  return false;
}

} // namespace

const llvm::DILocation *noted_loop(const llvm::Instruction &jump) {
  const llvm::MDNode *about = jump.getMetadata(llvm::LLVMContext::MD_loop);
  for (unsigned n = 1; about && n < about->getNumOperands(); ++n)
    if (const auto *written =
            llvm::dyn_cast<llvm::DILocation>(about->getOperand(n)))
      return written;
  return nullptr;
}

void write_out_made_loops(llvm::Function &function) {
  while (write_out_one(function))
    ;
}

} // namespace stemma
