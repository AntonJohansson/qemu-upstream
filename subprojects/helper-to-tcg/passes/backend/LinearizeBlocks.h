#pragma once

#include <llvm/ADT/SmallVector.h>
#include <llvm/IR/PassManager.h>

namespace llvm {
class BasicBlock;
class Function;
class Module;
} // namespace llvm

using LinearBlocks = llvm::SmallVector<llvm::BasicBlock *, 16>;
LinearBlocks linearizeBlocks(llvm::Module &M, llvm::Function &F,
                             llvm::FunctionAnalysisManager &FAM);
