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

#include "CmdLineOptions.h"
#include "Error.h"
#include "PseudoInst.h"
#include "TcgGlobalMap.h"
#include "ValueMapping.hpp"
#include "backend/TcgEmit.h"
#include "backend/TcgType.h"
#include "llvm-compat.h"

#include <llvm/IR/BasicBlock.h>
#include <llvm/IR/Constants.h>
#include <llvm/IR/DerivedTypes.h>
#include <llvm/IR/Function.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/IntrinsicInst.h>
#include <llvm/IR/Intrinsics.h>
#include <llvm/IR/Module.h>
#include <llvm/Transforms/Utils/Cloning.h>

using namespace llvm;

// Type to represent a list of free TcgV's that can be reused when
// we need a new temporary. Exists for the duration of a function,
// and is expected to be small <= 8 free TcgV's at any time.
//
// This justifies the type being an array, since iteration times to
// find a free element will be small.
using FreeListVector = SmallVector<TcgV, 8>;

// Finds the first TcgV in FreeList with a matching TcgSize and Kind
// Iterates over the FreeList to find a TcgV with matching TcgSize and Kind
static TcgV findFreeTcgV(FreeListVector &FreeList, uint32_t TcgSize,
                         TcgVKind Kind) {
    for (size_t i = 0; i < FreeList.size(); ++i) {
        if (FreeList[i].TcgSize == TcgSize and FreeList[i].Kind == Kind) {
            TcgV Tcg = FreeList[i];
            // Swap-remove
            FreeList[i] = FreeList.back();
            FreeList.pop_back();
            return Tcg;
        }
    }
    return {};
}

static bool valueIsImmediateArg(TempAllocationData &TAD, const Value *V) {
    if (!isa<Argument>(V)) {
        return false;
    }
    // Assume arguments have already been mapped at this point.
    auto It = TAD.Map.find(V);
    assert(It != TAD.Map.end());
    return It->second.Kind == IrImmediate;
}

//
// Functions for mapping an LLVM Value to a TcgV
//

enum MapValueFlags {
    ForceNewValue = 1,
};

// Given an integer LLVM value assign it to a TcgV, either by creating a new
// one or finding a suitable one on the FreeList
static Expected<TcgV> mapInteger(TempAllocationData &TAD,
                                 const AnnotationMapTy &Annotations,
                                 const DebugInfoMapTy &DebugInfo,
                                 FreeListVector &FreeList, const Value *V,
                                 uint32_t flags) {
    auto *Ty = cast<IntegerType>(V->getType());

    uint32_t LlvmSize = Ty->getBitWidth();
    if (LlvmSize > 64) {
        return mkError("Bit widths > 64 are not supported: ", V);
    }

    // If the value has an associated name from the debug information, use it
    StringRef Name{};
    if (auto It = DebugInfo.find(V); It != DebugInfo.end()) {
        Name = It->second.VarName;
    }

    if ((flags & ForceNewValue) != 0) {
        uint32_t TcgSize = llvmToTcgSize(LlvmSize);
        auto Tcg = TcgV::makeTemp(TcgSize, LlvmSize, IrValue);
        Tcg.Name = Name;
        Tcg.HasName = !Name.empty();
        return TAD.map(V, Tcg);
    } else {
        // Non-constant integer
        uint32_t TcgSize = 0;
        // TODO(anjo): Hacky
        if (auto *ICmp = dyn_cast<ICmpInst>(V)) {
            // icmp's return i1's and are used as either 32-bit or 64-bit TCGv
            // in QEMU.  Assume the TcgSize from operands.
            assert(LlvmSize == 1);
            auto *IntTy0 =
                dyn_cast<IntegerType>(ICmp->getOperand(0)->getType());
            if (!IntTy0) {
                return mkError("Icmp on non-integer type");
            }
            TcgSize = llvmToTcgSize(IntTy0->getBitWidth());
        } else {
            // Normal integer, get the TcgSize from the LlvmSize as for
            // constants
            TcgSize = llvmToTcgSize(LlvmSize);
        }

        TcgV Tcg = findFreeTcgV(FreeList, TcgSize, IrValue);
        if (Tcg.Kind != IrInvalid) {
            // Found a TcgV of the corresponding TcgSize, update LlvmSize
            Tcg.LlvmSize = LlvmSize;
            return TAD.map(V, Tcg);
        } else {
            // Otherwise, create a new value
            auto Tcg = TcgV::makeTemp(TcgSize, LlvmSize, IrValue);
            Tcg.Name = Name;
            Tcg.HasName = !Name.empty();
            return TAD.map(V, Tcg);
        }
    }
}

// Given an vector LLVM value assign it to a TcgV, either by creating a new
// one or finding a suitable one on the FreeList.  Special care is taken to
// map individual elements of constant vectors.
static Expected<TcgV> mapVector(TempAllocationData &TAD,
                                const AnnotationMapTy &Annotations,
                                const DebugInfoMapTy &DebugInfo,
                                FreeListVector &FreeList, const Value *V,
                                VectorType *VecTy, uint32_t flags) {
    auto *IntTy = dyn_cast<IntegerType>(VecTy->getElementType());
    if (!IntTy) {
        return mkError("Vectors of non-integer element type not supported!\n");
    }
    uint32_t ElementCount = compat::getVectorElementCount(VecTy);
    uint32_t ElementWidth = IntTy->getBitWidth();

    if (ElementWidth == 1) {
        return mkError("Invalid vector width");
    }

    // If the value has an associated name from the debug information, use it
    StringRef Name{};
    if (auto It = DebugInfo.find(V); It != DebugInfo.end()) {
        Name = It->second.VarName;
    }

    if (auto *ICmp = dyn_cast<ICmpInst>(V)) {
        auto *VecTy = cast<VectorType>(ICmp->getOperand(0)->getType());
        auto *IntTy = cast<IntegerType>(VecTy->getElementType());
        ElementWidth = IntTy->getBitWidth();
    }

    uint32_t VectorWidth = ElementCount * ElementWidth;

    // Create or find a TcgV
    TcgV Tcg = findFreeTcgV(FreeList, VectorWidth, IrPtrToOffset);
    if (Tcg.Kind != IrInvalid) {
        Tcg.LlvmSize = ElementWidth;
        Tcg.VectorElementCount = ElementCount;
    } else {
        Tcg = TcgV::makeVector(VectorWidth, ElementWidth, ElementCount);
        Tcg.Name = Name;
        Tcg.HasName = !Name.empty();
    }

    return TAD.map(V, Tcg);
}

// Given an pointer LLVM value assign it to a TcgV, either by creating a new
// one or finding a suitable one on the FreeList.
static Expected<TcgV> mapPointer(TempAllocationData &TAD,
                                 const AnnotationMapTy &Annotations,
                                 const DebugInfoMapTy &DebugInfo,
                                 FreeListVector &FreeList, const Value *V,
                                 uint32_t flags) {
    // If the value has an associated name from the debug information, use it
    StringRef Name{};
    if (auto It = DebugInfo.find(V); It != DebugInfo.end()) {
        Name = It->second.VarName;
    }

    if (auto *Alloca = dyn_cast<AllocaInst>(V)) {
        // `alloca`s represent stack variables in LLVM IR and return
        // pointers, we can simply map them to `IrValue`s
        auto *IntTy = dyn_cast<IntegerType>(Alloca->getAllocatedType());
        if (!IntTy) {
            return mkError("alloca with unsupported type: ", V);
        }

        const uint32_t LlvmBitWidth = IntTy->getBitWidth();
        if (LlvmBitWidth > 64) {
            return mkError("alloca with unsupported size: ", V);
        }
        const uint32_t TcgBitWidth = llvmToTcgSize(LlvmBitWidth);

        // find or create a new IrValue
        TcgV Tcg = findFreeTcgV(FreeList, TcgBitWidth, IrValue);
        if (Tcg.Kind != IrInvalid) {
            return TAD.map(V, Tcg);
        } else {
            auto Tcg = TcgV::makeTemp(TcgBitWidth, LlvmBitWidth, IrValue);
            Tcg.Name = Name;
            Tcg.HasName = !Name.empty();
            return TAD.map(V, Tcg);
        }
    } else {
        // Otherwise, find or create a new IrPtr of the target pointer size
        TcgV Tcg = findFreeTcgV(FreeList, GuestPtrSize, IrPtr);
        if (Tcg.Kind != IrInvalid) {
            return TAD.map(V, Tcg);
        } else {
            auto Tcg = TcgV::makeTemp(GuestPtrSize, GuestPtrSize, IrPtr);
            Tcg.Name = Name;
            Tcg.HasName = !Name.empty();
            return TAD.map(V, Tcg);
        }
    }

    return mkError("Unable to map constant ", V);
}

// Given a LLVM value, assigns a TcgV by type (integer, pointer, vector).  If
// the given value has already been mapped to a TcgV, return it.
static Expected<TcgV> mapValue(TempAllocationData &TAD,
                               const AnnotationMapTy &Annotations,
                               const DebugInfoMapTy &DebugInfo,
                               FreeListVector &FreeList, const Value *V,
                               uint32_t flags = 0) {
    // Return previously mapped value
    auto It = TAD.Map.find(V);
    if (It != TAD.Map.end()) {
        return It->second;
    }

    Type *Ty = V->getType();
    if (isa<IntegerType>(Ty)) {
        return mapInteger(TAD, Annotations, DebugInfo, FreeList, V, flags);
    } else if (isa<PointerType>(Ty)) {
        return mapPointer(TAD, Annotations, DebugInfo, FreeList, V, flags);
    } else if (isa<VectorType>(Ty)) {
        return mapVector(TAD, Annotations, DebugInfo, FreeList, V,
                         cast<VectorType>(Ty), flags);
    }

    return mkError("Unable to map value ", V);
}

static bool shouldSkipInstruction(const Instruction *const I,
                                  bool SkipReturnMov) {
    // Skip returns if we're skipping return mov's
    if (isa<ReturnInst>(I) and SkipReturnMov) {
        return true;
    }
    // Skip assertions
    auto Call = dyn_cast<CallInst>(I);
    if (!Call) {
        return false;
    }
    Function *F = Call->getCalledFunction();
    if (!F) {
        return false;
    }
    StringRef Name = F->getName();
    return (Name == "__assert_fail" or Name == "g_assertion_message_expr" or
            isa<DbgValueInst>(I) or isa<DbgLabelInst>(I) or
            isa<DbgDeclareInst>(I));
}

static bool shouldSkipValue(const Value *const V) {
    return (isa<GlobalValue>(V) or isa<ConstantExpr>(V) or isa<BasicBlock>(V));
}

// Wrapper function to extract operands from GEP, call,
// and other instruction
static const iterator_range<User::const_op_iterator>
getOperands(const Instruction *const I) {
    switch (I->getOpcode()) {
    case Instruction::GetElementPtr:
        return cast<GetElementPtrInst>(I)->operands();
    case Instruction::Call:
        return cast<CallInst>(I)->args();
    default:
        return I->operands();
    }
}

// A mapping of the return TCG variable to the value RetV is valid
// if no use of an argument is found between the use of value (where
// IBegin/BbBegin starts) and it's definition
// use of an argument is found between the old mapping
// and the new.
static bool isRetMapValid(TempAllocationData &TAD,
                          LinearBlocks::const_reverse_iterator BeginBB,
                          LinearBlocks::const_reverse_iterator EndBB,
                          BasicBlock::const_reverse_iterator BeginInst,
                          BasicBlock::const_reverse_iterator EndInst,
                          const Value *RetV) {
    auto ItBB = BeginBB;
    auto ItInst = BeginInst;

    do {
        do {
            const Instruction &I = *ItInst;
            if (cast<Value>(&I) == RetV) {
                return true;
            }
            for (auto &V : getOperands(&I)) {
                if (!valueIsImmediateArg(TAD, V)) {
                    return false;
                }
            }
        } while (++ItInst != EndInst);

        ++ItBB;
        EndInst = (*ItBB)->rend();
        ItInst = (*ItBB)->rbegin();
    } while (ItBB != EndBB);

    return false;
}

static bool valueIsReference(const Value *V) {
    if (auto *Call = dyn_cast<CallInst>(V)) {
        auto *F = Call->getCalledFunction();
        if (AllowDeclCall && F->isDeclaration()) {
            return true;
        }
    }
    return false;
}

static bool instructionClobbersArguments(const Instruction *I) {
    if (auto *Call = dyn_cast<CallInst>(I)) {
        auto *F = Call->getCalledFunction();
        if (AllowDeclCall && F->isDeclaration() and
            !compat::isFunctionQemuHelper(F->getName())) {
            return true;
        } else if (F->isIntrinsic() and
                   F->getIntrinsicID() == Intrinsic::usub_sat) {
            // TODO: usub_sat maps to tcg_gen_ussub_*() which clobbers
            // arguments, if this changes on QEMUs end get rid of this.
            return true;
        }
    }
    return false;
}

static void removeDefinedVariable(TempAllocationData &TAD,
                                  FreeListVector &FreeList,
                                  const Instruction *I) {
    auto It = TAD.Map.find(cast<Value>(I));
    if (!isa<Argument>(I) and It != TAD.Map.end() and
        !cast<Value>(I)->getType()->isVoidTy()) {
        TcgV &Tcg = It->second;
        switch (Tcg.Kind) {
        case IrValue:
        case IrPtr:
        case IrPtrToOffset:
            FreeList.push_back(Tcg);
            break;
        case IrImmediate:
            break;
        default:
            abort();
        }
    }
}

Error allocateTemporaries(const Function &F, const LinearBlocks &Blocks,
                          const AnnotationMapTy &Annotations,
                          const DebugInfoMapTy &DebugInfo, CEmitter &C,
                          const TcgGlobalMap &TcgGlobals,
                          TempAllocationData &TAD) {
    FreeListVector FreeList;

    errs() << "Allocating temporaries for " << F.getName() << "\n";

    // The PrepareForOptPass removes all functions with non-int/void return
    // types, assert this assumption.
    Type *RetTy = F.getReturnType();
    assert(isa<IntegerType>(RetTy) or RetTy->isVoidTy());
    // Map integer return values
    if (auto IntTy = dyn_cast<IntegerType>(RetTy)) {
        TAD.flags |= ReturnsValue;
        TAD.ReturnValue = TcgV::makeTemp(llvmToTcgSize(IntTy->getBitWidth()),
                                         IntTy->getBitWidth(), IrValue);
    }

    // Skip mov's to return value if possible, results of previous
    // instructions might have been assigned the return value.
    //
    // This is possible if:
    //   1. The return value is not an argument.
    //   2. The return value is not a constant.
    //   3. No use of an argument has occured after the definition of the
    //      value being returned.
    {
        auto Begin = Blocks.rbegin();
        auto End = Blocks.rend();
        const Instruction &I = *(*Begin)->rbegin();

        auto Ret = dyn_cast<ReturnInst>(&I);
        if (Ret and Ret->getNumOperands() == 1) {
            Value *RetV = Ret->getReturnValue();
            bool ValidRetV = !isa<Argument>(RetV) and !isa<ConstantInt>(RetV);
            if (ValidRetV and
                isRetMapValid(TAD, Begin, End, (*Begin)->rbegin(),
                              (*Begin)->rend(), RetV)) {
                assert(TAD.hasReturnValue());
                TAD.Map.try_emplace(RetV, TAD.ReturnValue);
                TAD.flags |= SkipReturnMov;
            }
        }
    }

    // Iterate over instructions in reverse and try to allocate TCG
    // variables.
    //
    // The algorithm is very straight forward, we keep a FreeList of TCG
    // variables we can reuse.  Variables are allocated on first use and
    // "freed" on definition.
    //
    // We allow reuse of the return TCG variable in order to save one
    // variable and skip the return mov if possible.  Since source and
    // return variables can overlap, when take the conservative route and
    // only allow reuse of the return variable if no arguments have been
    // used.

    bool SeenArgUse = false;

    for (auto ItBB = Blocks.rbegin(), ItBBEnd = Blocks.rend(); ItBB != ItBBEnd;
         ++ItBB) {
        const BasicBlock *BB = *ItBB;
        // Loop over instructions in the basic block in reverse
        for (auto ItInst = BB->rbegin(), ItInstEnd = BB->rend();
             ItInst != ItInstEnd; ++ItInst) {
            const Instruction &I = *ItInst;
            if (shouldSkipInstruction(&I, TAD.flags & SkipReturnMov)) {
                continue;
            }

            {
                auto It = TAD.Map.find(&I);
                if (It != TAD.Map.end() and (It->second.Kind == IrImmediate or
                                             It->second.ConstantExpression)) {
                    errs() << "SKIPPING MAPPED CONSTEXPR: " << It->second.Name
                           << "\n";
                    continue;
                }
            }

            errs() << "  For: " << I << "\n";

            // For calls to the identity mapping pseudo instruction
            // we simply want to propagate the type allocated for the result
            // of the call to the operand.
            if (isa<CallInst>(&I)) {
                auto *Call = cast<CallInst>(&I);
                PseudoInst Inst = getPseudoInstFromCall(Call);
                if (Inst == IdentityMap) {
                    Value *Arg = Call->getArgOperand(0);
                    auto It = TAD.Map.find(cast<Value>(&I));
                    assert(It != TAD.Map.end());
                    const TcgV Original = It->second;
                    errs() << "    Identity mapping";
                    if (TAD.Map.find(Arg) != TAD.Map.end()) {
                        errs() << " (forward)\n";
                        // Propagate forward
                        Expected<TcgV> Tcg = mapValue(TAD, Annotations,
                                                      DebugInfo, FreeList, Arg);
                        assert(Tcg);

                        errs() << "      > Arg TcgSize: " << Tcg.get().TcgSize
                               << "\n";
                        errs() << "      > Ret TcgSize: " << Original.TcgSize
                               << "\n";
                        errs() << "      > Arg LlvmSize: "
                               << (int)Tcg.get().LlvmSize << "\n";
                        errs() << "      > Ret LlvmSize: "
                               << (int)Original.LlvmSize << "\n";
                        errs() << "      > Arg Kind: " << (int)Tcg.get().Kind
                               << "\n";
                        errs() << "      > Ret Kind: " << (int)Original.Kind
                               << "\n";

                        TcgV Propagated = Tcg.get();
                        Propagated.LlvmSize = Original.LlvmSize;
                        Propagated.VectorElementCount =
                            Original.VectorElementCount;
                        if (Original.Kind == IrPtrToOffset and
                            (Tcg.get().Kind == IrPtrToOffset or
                             Tcg.get().Kind == IrPtr)) {
                            Propagated.TcgSize = Original.TcgSize;
                        }
                        if (Original.Kind == IrPtrToOffset and
                            Tcg.get().Kind == IrPtr) {
                            Propagated.Kind = IrPtrToOffset;
                        }

                        TAD.Map[cast<Value>(&I)] = Propagated;

                        errs() << "      Arg: " << *Arg << "\n";
                        errs() << "      Ret: " << Propagated.Id << "\n";
                        errs() << "      < Arg TcgSize: " << Tcg.get().TcgSize
                               << "\n";
                        errs() << "      < Ret TcgSize: " << Propagated.TcgSize
                               << "\n";
                        errs() << "      < Arg LlvmSize: "
                               << (int)Tcg.get().LlvmSize << "\n";
                        errs() << "      < Ret LlvmSize: "
                               << (int)Propagated.LlvmSize << "\n";
                        errs() << "      < Arg Kind: " << (int)Tcg.get().Kind
                               << "\n";
                        errs() << "      < Ret Kind: " << (int)Propagated.Kind
                               << "\n";
                    } else {
                        errs() << " (backward)\n";
                        // Propagate back
                        TcgV Propagated = It->second;
                        // if (Propagated.Kind == IrPtrToOffset and
                        //     TAD.Map.find(Arg) != TAD.Map.end()) {
                        //     Propagated.
                        // }
                        //  TODO(anjo): Nasty
                        if (auto *IntTy =
                                dyn_cast<IntegerType>(Arg->getType())) {
                            Propagated.LlvmSize = IntTy->getBitWidth();
                        }
                        TAD.map(Arg, Propagated);

                        errs() << "      Arg: " << *Arg << "\n";
                        errs() << "      Ret: " << It->second.Id << "\n";
                        errs()
                            << "      Tcg: " << (int)It->second.TcgSize << "\n";
                        errs() << "      Llvm: " << (int)It->second.LlvmSize
                               << "\n";
                        errs()
                            << "      Kind: " << (int)It->second.Kind << "\n";
                    }
                    continue;
                }
            }

            // Check if we've encountered any non-immediate argument yet
            for (const Use &U : getOperands(&I)) {
                if (valueIsImmediateArg(TAD, U)) {
                    SeenArgUse = true;
                }
            }

            // Free up variables as they are defined, iteration is in post
            // order meaning uses of vars always occur before definitions.
            bool AllowDestReuse = !instructionClobbersArguments(&I);
            if (AllowDestReuse) {
                removeDefinedVariable(TAD, FreeList, &I);
            }

            // Loop over operands and assign TcgV's. On first encounter of a
            // given operand we assign a new TcgV from the FreeList.
            for (const Use &V : getOperands(&I)) {
                auto It = TAD.Map.find(V);
                if (It != TAD.Map.end() or shouldSkipValue(V)) {
                    continue;
                }

                uint32_t Flags = 0;
                if (valueIsReference(V)) {
                    Flags |= ForceNewValue;
                }

                Expected<TcgV> Tcg =
                    mapValue(TAD, Annotations, DebugInfo, FreeList, V, Flags);
                if (!Tcg) {
                    return Tcg.takeError();
                }

                errs() << "    Arg: " << *V << "\n";
                errs() << "    Ret: " << Tcg.get().Id << "\n";
                errs() << "      Tcg: " << Tcg.get().TcgSize << "\n";
                errs() << "      Llvm: " << (int)Tcg.get().LlvmSize << "\n";
                errs() << "      Kind: " << Tcg.get().Kind << "\n";

                // If our value V got mapped to the return value,
                // make sure the mapping is valid
                //
                // A mapping to the return value is valid as long as
                // an argument has not been used.  This is to prevent
                // clobbering in the case that arguments and the return
                // value overlap.
                if (TAD.hasReturnValue() and *Tcg == TAD.ReturnValue) {
                    bool Valid = isRetMapValid(TAD, ItBB, ItBBEnd, ItInst,
                                               ItInstEnd, V);
                    if (!SeenArgUse and Valid) {
                        continue;
                    }

                    // The mapping was not valid, erase it and assign a new
                    // one
                    TAD.Map.erase(V);
                    Expected<TcgV> Tcg = mapValue(TAD, Annotations, DebugInfo,
                                                  FreeList, V, Flags);
                    if (!Tcg) {
                        return Tcg.takeError();
                    }
                }
            }

            // Free up variables as they are defined, iteration is in post
            // order meaning uses of vars always occur before definitions.
            if (!AllowDestReuse) {
                removeDefinedVariable(TAD, FreeList, &I);
            }
        }
    }

    return Error::success();
}
