//
//  Copyright(c) 2024 rev.ng Labs Srl. All Rights Reserved.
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

#include "Demangle.h"
#include "llvm-compat.h"
#include <Error.h>
#include <FunctionAnnotation.h>
#include <PrepareForOptPass.h>

#include <llvm/IR/Constants.h>
#include <llvm/IR/Function.h>
#include <llvm/IR/Instruction.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/Intrinsics.h>
#include <llvm/IR/Mangler.h>
#include <llvm/IR/Module.h>
#include <llvm/ADT/SmallPtrSet.h>
#include <llvm/Transforms/Utils/Local.h>

#include <queue>
#include <set>

using namespace llvm;

static Expected<Annotation> parseAnnotationStr(StringRef Str,
                                               uint32_t num_function_args) {
    Annotation Ann;

    Str = Str.trim();

    if (Str.consume_front("helper-to-tcg")) {
        Ann.Kind = AnnotationKind::HelperToTcg;
        // Early return, no additional info to parse from annotation string
        return Ann;
    } else if (Str.consume_front("immediate")) {
        Ann.Kind = AnnotationKind::Immediate;
    } else if (Str.consume_front("ptr-to-offset")) {
        Ann.Kind = AnnotationKind::PtrToOffset;
    } else if (Str.consume_front("returns-immediate")) {
        Ann.Kind = AnnotationKind::ReturnsImmediate;
        // Early return, no additional info to parse from annotation string
        return Ann;
    } else {
        return mkError("Unknown annotation");
    }

    // Parse comma separated list of argument indices

    if (!Str.consume_front(":")) {
        return mkError("Expected \":\"");
    }

    Str = Str.ltrim(' ');
    do {
        Str = Str.ltrim(' ');
        uint32_t i = 0;
        Str.consumeInteger(10, i);
        if (i >= num_function_args) {
            return mkError("Annotation has out of bounds argument index");
        }
        Ann.ArgIndices.push_back(i);
    } while (Str.consume_front(","));

    return Ann;
}

static void collectAnnotations(Module &M, AnnotationMapTy &ResultAnnotations) {
    // cast over dyn_cast is being used here to
    // assert that the structure of
    //
    //     llvm.global.annotation
    //
    // is what we expect.

    GlobalVariable *GA = M.getGlobalVariable("llvm.global.annotations");
    if (!GA) {
        return;
    }

    // Get the metadata which is stored in the first op
    auto *CA = cast<ConstantArray>(GA->getOperand(0));
    // Loop over metadata
    for (Value *CAOp : CA->operands()) {
        auto *Struct = cast<ConstantStruct>(CAOp);
        assert(Struct->getNumOperands() >= 2);

        Function *F = nullptr;
        ConstantDataArray *AnnData = nullptr;
#if LLVM_VERSION_MAJOR >= 15
        F = cast<Function>(Struct->getOperand(0));
        AnnData = cast<ConstantDataArray>(Struct->getOperand(1)->getOperand(0));
#else
        Constant *UseOfF = Struct->getOperand(0);
        if (isa<UndefValue>(UseOfF)) {
            continue;
        }
        F = cast<Function>(UseOfF->getOperand(0));
        auto *AnnVar =
            cast<GlobalVariable>(Struct->getOperand(1)->getOperand(0));
        AnnData = cast<ConstantDataArray>(AnnVar->getOperand(0));
#endif

        StringRef AnnStr = AnnData->getAsString();
        AnnStr = AnnStr.substr(0, AnnStr.size() - 1);
        Expected<Annotation> Ann = parseAnnotationStr(AnnStr, F->arg_size());
        if (!Ann) {
            dbgs() << "Failed to parse annotation: \"" << Ann.takeError()
                   << "\" for function " << F->getName() << "\n";
            continue;
        }

        // TODO(anjo): LLVM <= 14 doesn't preserve function annotations for
        // declarations, allow annotations for
        //
        //   void ${name}();
        //
        // to be attached by a dummy function
        //
        //   void ann_${name}() {}
        //
        const std::string FuncName = getDemangledFunctionName(F->getName());
        StringRef FuncNameRef(FuncName);
        if (FuncNameRef.consume_front("ann_")) {
            for (auto &MapF : M) {
                const std::string NewFuncName =
                    getDemangledFunctionName(MapF.getName());
                if (NewFuncName == FuncNameRef) {
                    F = &MapF;
                    break;
                }
            }
        }

        ResultAnnotations[F].push_back(*Ann);
    }
}

inline bool hasValidReturnTy(const Module &M, const Function *F) {
    Type *RetTy = F->getReturnType();
    return RetTy->isStructTy() ||
           RetTy == Type::getVoidTy(F->getContext()) ||
           RetTy == Type::getInt8Ty(M.getContext()) ||
           RetTy == Type::getInt16Ty(M.getContext()) ||
           RetTy == Type::getInt32Ty(M.getContext()) ||
           RetTy == Type::getInt64Ty(M.getContext());
}

// Functions that should be removed:
//   - No helper-to-tcg annotation (if TranslateAllHelpers == false);
//   - Invalid (non-integer/void) return type
static bool shouldRemoveFunction(const Module &M, const Function &F,
                                 const AnnotationMapTy &AnnotationMap,
                                 bool TranslateAllHelpers) {
    if (F.isDeclaration()) {
        return false;
    }

    if (!hasValidReturnTy(M, &F)) {
        return true;
    }

    auto hasCorrectAnnotation = [](const Annotation &Ann) {
        return Ann.Kind == AnnotationKind::HelperToTcg;
    };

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

        const std::string Name = getDemangledFunctionName(F->getName());

        // Check for llvm-to-tcg annotation
        if (TranslateAllHelpers and compat::isFunctionQemuHelper(Name)) {
            return false;
        } else {
            auto It = AnnotationMap.find(F);
            if (It != AnnotationMap.end()) {
                const auto &AnnotationVec = It->second;
                auto Res = find_if(AnnotationVec, hasCorrectAnnotation);
                if (Res != AnnotationVec.end()) {
                    return false;
                }
            }
        }

        // Push functions that call F to the worklist, this way we retain
        // functions that are being called by functions with the llvm-to-tcg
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

static void cullUnusedFunctions(Module &M, AnnotationMapTy &Annotations,
                                bool TranslateAllHelpers) {
    SmallVector<Function *, 16> FunctionsToRemove;
    for (auto &F : M) {
        if (shouldRemoveFunction(M, F, Annotations, TranslateAllHelpers)) {
            FunctionsToRemove.push_back(&F);
        }
    }

    for (Function *F : FunctionsToRemove) {
        Annotations.erase(F);
        F->setComdat(nullptr);
        F->deleteBody();
    }
}

struct RetAddrReplaceInfo {
    User *Parent;
    unsigned OpIndex;
    Type *Ty;
};

static void replaceRetaddrWithUndef(Module &M) {
    // Replace uses of llvm.returnaddress arguments to cpu_ld* w. undef,
    // and let optimizations remove it.  Needed as llvm.returnaddress is
    // not reprensentable in TCG.
    SmallVector<RetAddrReplaceInfo, 24> UsesToReplace;
    Function *Retaddr = compat::Intrinsic::getOrInsertDeclaration(
        &M, Intrinsic::returnaddress, {});
    // Loop over all calls to llvm.returnaddress
    for (auto *CallUser : Retaddr->users()) {
        auto *Call = dyn_cast<CallInst>(CallUser);
        if (!Call) {
            continue;
        }
        for (auto *PtrToIntUser : Call->users()) {
            auto *Cast = dyn_cast<PtrToIntInst>(PtrToIntUser);
            if (!Cast) {
                continue;
            }
            for (Use &U : Cast->uses()) {
                auto *Call = dyn_cast<CallInst>(U.getUser());
                Function *F = Call->getCalledFunction();
                const std::string Name = getDemangledFunctionName(F->getName());
                if (compat::isFunctionQemuLoadStore(Name)) {
                    UsesToReplace.push_back({
                        .Parent = U.getUser(),
                        .OpIndex = U.getOperandNo(),
                        .Ty = U->getType(),
                    });
                }
            }
        }
    }

    // Defer replacement to not invalidate iterators
    for (RetAddrReplaceInfo &RI : UsesToReplace) {
        auto *Undef = UndefValue::get(RI.Ty);
        RI.Parent->setOperand(RI.OpIndex, Undef);
    }
}

PreservedAnalyses PrepareForOptPass::run(Module &M,
                                         ModuleAnalysisManager &MAM) {
    collectAnnotations(M, ResultAnnotations);
    cullUnusedFunctions(M, ResultAnnotations, TranslateAllHelpers);
    replaceRetaddrWithUndef(M);
    // Remove noinline function attributes automatically added by -O0, add
    // alwaysinline attribute to functions with a struct return value, these
    // can not be translated to TCG currently and we rely on inlining to hopefully
    // get rid of them.
    for (Function &F : M) {
        if (F.hasFnAttribute(Attribute::AttrKind::NoInline)) {
            F.removeFnAttr(Attribute::AttrKind::NoInline);
        }
        if (F.getReturnType()->isStructTy()) {
            F.addFnAttr(Attribute::AttrKind::AlwaysInline);
        }
    }

    for (Function &F : M) {
        SmallPtrSet<const char *, 8> EncounteredNames;
        for (auto &BB : F) {
            for (Instruction &I : BB) {
                if (I.isDebugOrPseudoInst()) {
                    if (const auto *Dbg = dyn_cast<DbgValueInst>(&I)) {
                        StringRef BaseType{};
                        StringRef VarName{};
                        if (auto *Derived = dyn_cast<DIDerivedType>(Dbg->getVariable()->getType())) {
                            BaseType = Derived->getBaseType()->getName();
                        }
                        VarName = Dbg->getVariable()->getName();
                        if (ResultDebugInfo.find(Dbg->getValue(0)) == ResultDebugInfo.end() and !EncounteredNames.contains(VarName.data())) {
                            ResultDebugInfo[Dbg->getValue(0)] = {VarName, BaseType};
                            EncounteredNames.insert(VarName.data());
                        }
                    }
                }
            }
        }
    }

    return PreservedAnalyses::none();
}
