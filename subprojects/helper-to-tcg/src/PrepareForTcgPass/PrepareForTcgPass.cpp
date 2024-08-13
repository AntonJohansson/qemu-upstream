//
//  Copyright(c) 2026 rev.ng Labs Srl. All Rights Reserved.
//
//  This program is free software; you can redistribute it and/or modify
//  it under the terms of the GNU General Public License as published by
//  the Free Software Foundation; either version 2 of the License, or
//  (at your option) any later version.
//
//  This program is distributed in the hope that it will be useful,
//  but WITHOUT ANY WARRANTY; without even the implied warranty of
//  MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
//  GNU General Public License for more details.
//
//  You should have received a copy of the GNU General Public License
//  along with this program; if not, see <http://www.gnu.org/licenses/>.
//

#include "PrepareForTcgPass.hpp"
#include "CanonicalizeIR.hpp"
#include "IdentityMap.hpp"
#include "MapDebugInfoAnalysis.hpp"
#include "MapTcgGlobalAnalysis.hpp"
#include "TransformGEPs.hpp"

#include <llvm/ADT/SCCIterator.h>
#include <llvm/ADT/SmallPtrSet.h>
#include <llvm/IR/Function.h>
#include <llvm/IR/InstIterator.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/Module.h>
#include <llvm/Transforms/Utils/Local.h>

using namespace llvm;

static void removeUnsupportedFunctions(Module &M, ModuleAnalysisManager &MAM) {
    // Iterate over all Strongly Connected Components (SCCs), a SCC implies
    // the existence of loops if:
    //   - it has more than one node, or;
    //   - it has a self-edge.
    SmallPtrSet<Function *, 16> FunctionsToRemove;
    for (Function &F : M) {
        if (F.isDeclaration()) {
            continue;
        }
        // The canonicalizer and TCG backend require direct callees. Keep
        // helpers containing indirect calls on QEMU's normal helper path.
        for (Instruction &I : instructions(F)) {
            auto *Call = dyn_cast<CallBase>(&I);
            if (Call && !Call->getCalledFunction()) {
                FunctionsToRemove.insert(&F);
                break;
            }
        }
        for (auto It = scc_begin(&F); !It.isAtEnd(); ++It) {
            if (It.hasCycle()) {
                FunctionsToRemove.insert(&F);
                break;
            }
        }
    }

    for (Function *F : FunctionsToRemove) {
        F->setComdat(nullptr);
        F->deleteBody();
    }
}

inline void demotePhis(Function &F) {
    if (F.isDeclaration()) {
        return;
    }

    SmallVector<PHINode *, 10> Phis;
    for (auto &I : instructions(F)) {
        if (auto *Phi = dyn_cast<PHINode>(&I)) {
            Phis.push_back(Phi);
        }
    }

    for (auto *Phi : Phis) {
        DemotePHIToStack(Phi);
    }
}

PreservedAnalyses PrepareForTcgPass::run(Module &M,
                                         ModuleAnalysisManager &MAM) {
    removeUnsupportedFunctions(M, MAM);
    for (Function &F : M) {
        demotePhis(F);
    }
    const auto &Mappings = MAM.getResult<MapTcgGlobalAnalysis>(M);
    const auto &DebugInfo = MAM.getResult<MapDebugInfoAnalysis>(M);
    for (Function &F : M) {
        transformGEPs(M, F, Mappings.Globals, Mappings.TypeIndexMap, DebugInfo);
    }
    canonicalizeIR(M, MAM, VL);
    for (Function &F : M) {
        identityMap(M, F);
    }
    // The mapping table is unchanged, and the generated pseudo instructions
    // refer to the type indices assigned by this analysis.
    PreservedAnalyses PA;
    PA.preserve<MapTcgGlobalAnalysis>();
    return PA;
}
