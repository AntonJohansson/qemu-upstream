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

#include "PrepareForOptPass.hpp"
#include "CmdLineOptions.hpp"
#include "LlvmCompat.hpp"
#include "MapAnnotationAnalysis.hpp"

#include <llvm/ADT/SmallPtrSet.h>
#include <llvm/ADT/StringRef.h>
#include <llvm/ADT/StringSet.h>
#include <llvm/Demangle/Demangle.h>
#include <llvm/IR/Constants.h>
#include <llvm/IR/Function.h>
#include <llvm/IR/Instruction.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/Module.h>

#include <queue>
#include <set>

using namespace llvm;

static void demangleFunctionNames(Module &M) {
    ItaniumPartialDemangler Demangler;
    StringSet DemangledNames;
    for (Function &F : M) {
        if (Demangler.partialDemangle(F.getName().str().c_str())) {
            // partialDemangle() returns true on failure,
            // name not mangled so skip.
            continue;
        }

        char *BaseName = Demangler.getFunctionBaseName(nullptr, nullptr);
        if (!BaseName) {
            continue;
        }

        // If another function had the same basename we just accept and
        // use the mangled name.
        if (DemangledNames.contains(BaseName)) {
            free(BaseName);
            continue;
        }
        DemangledNames.insert(BaseName);

        // Overwrite function name by its base name, this gives us better
        // naming in generated code without having to carry around a separate
        // Function -> StringRef mapping for names.
        F.setName(BaseName);

        free(BaseName);
    }
}

inline bool hasValidReturnTy(const Module &M, const Function *F) {
    Type *RetTy = F->getReturnType();
    return RetTy->isStructTy() || RetTy == Type::getVoidTy(F->getContext()) ||
           RetTy == Type::getInt8Ty(M.getContext()) ||
           RetTy == Type::getInt16Ty(M.getContext()) ||
           RetTy == Type::getInt32Ty(M.getContext()) ||
           RetTy == Type::getInt64Ty(M.getContext());
}

// Functions that should be removed:
//   - No helper-to-tcg annotation (if TranslateAllHelpers == false);
//   - Invalid (non-integer/void) return type
static bool shouldRemoveFunction(const Module &M, const Function &F,
                                 const AnnotationMapTy &AnnotationMap) {
    if (F.isDeclaration()) {
        return false;
    }

    if (!hasValidReturnTy(M, &F)) {
        return true;
    }

    std::queue<const Function *> Worklist;
    std::set<const Function *> Visited;
    Worklist.push(&F);
    while (!Worklist.empty()) {
        const Function *F = Worklist.front();
        Worklist.pop();
        if (F->isDeclaration() or Visited.find(F) != Visited.end()) {
            continue;
        }
        Visited.insert(F);

        if (TranslateAllHelpers and
            compat::startswith(F->getName(), "helper_")) {
            // If --translate-all-helpers is provided and `F` starts with
            // "helper_*", then don't skip it.
            return false;
        } else if (auto It = AnnotationMap.find(F); It != AnnotationMap.end()) {
            // Otherwise check "helper-to-tcg" annotation.
            const Annotations &Ann = It->second;
            if (Ann.isSet(FunctionAnnotation::HelperToTcg)) {
                return false;
            }
        }

        // Push functions that call `F` to the worklist, this way we retain
        // functions that are being called by functions with the "helper-to-tcg"
        // annotation.
        for (const User *U : F->users()) {
            auto Call = dyn_cast<CallInst>(U);
            if (!Call) {
                continue;
            }
            const Function *ParentF = Call->getParent()->getParent();
            Worklist.push(ParentF);
        }
    }

    return true;
}

static void cullUnusedFunctions(Module &M, AnnotationMapTy &Annotations) {
    SmallPtrSet<Function *, 16> FunctionsToRemove;
    for (auto &F : M) {
        if (shouldRemoveFunction(M, F, Annotations)) {
            FunctionsToRemove.insert(&F);
        }
    }

    for (Function *F : FunctionsToRemove) {
        Annotations.erase(F);
        F->setComdat(nullptr);
        F->deleteBody();
    }
}

PreservedAnalyses PrepareForOptPass::run(Module &M,
                                         ModuleAnalysisManager &MAM) {
    demangleFunctionNames(M);
    auto &Annotations = MAM.getResult<MapAnnotationAnalysis>(M).Annotations;
    cullUnusedFunctions(M, Annotations);
    return PreservedAnalyses::none();
}
