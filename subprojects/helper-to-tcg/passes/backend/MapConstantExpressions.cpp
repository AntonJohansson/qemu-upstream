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

#include "DebugInfo.h"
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
#include <llvm/IR/Module.h>

using namespace llvm;

//
// Functions for mapping an LLVM Value to a TcgV
//

// Provides a C string representation of a ConstantInt
static std::string constantIntToStr(const ConstantInt *C) {
    SmallString<20> ResultStr;
    auto *Int = cast<ConstantInt>(C);
    const APInt Value = Int->getUniqueInteger();
    const char *SuffixStr = "";
    const bool Negative = Int->isNegative();
    if (Value.ugt(UINT32_MAX) or C->getBitWidth() == 64) {
        SuffixStr = Int->isNegative() ? "ll" : "ull";
    }
    if (Int->getBitWidth() == 1) {
        ResultStr = (Value.getBoolValue()) ? "true" : "false";
    } else {
        bool IsMax = (Negative) ? Value.isMaxSignedValue() : Value.isMaxValue();
        bool IsMin = Negative and Value.isMinSignedValue();
        unsigned Bitwidth = Value.getBitWidth();
        if (IsMax) {
            return Twine("INT").concat(Twine(Bitwidth)).concat("_MAX").str();
        } else if (IsMin) {
            return Twine("INT").concat(Twine(Bitwidth)).concat("_MIN").str();
        } else {
            Value.toString(ResultStr, 10, Value.isNegative(), true);
        }
    }
    return Twine(ResultStr).concat(SuffixStr).str();
}

static Expected<TcgV> tcgvFromIntegerType(const IntegerType *IntTy) {
    const uint32_t LlvmSize = IntTy->getBitWidth();
    if (LlvmSize > 64) {
        return mkError("Bit widths > 64 are not supported: ");
    }
    return TcgV::makeTemp(llvmToTcgSize(LlvmSize), LlvmSize, IrValue);
}

static Expected<TcgV> tcgvFromVectorType(const VectorType *VecTy) {
    auto *IntTy = cast<IntegerType>(VecTy->getElementType());
    const uint32_t ElementCount = compat::getVectorElementCount(VecTy);
    const uint32_t ElementWidth = IntTy->getBitWidth();
    // Only support vector elements of size 8,16,32,64.
    if (ElementWidth == 1) {
        return mkError("Invalid vector width");
    }
    const uint32_t VectorWidth = ElementCount * ElementWidth;
    return TcgV::makeVector(VectorWidth, ElementWidth, ElementCount);
}

static Expected<TcgV> tcgvFromType(const Type *Ty) {
    if (auto IntTy = dyn_cast<IntegerType>(Ty)) {
        return tcgvFromIntegerType(IntTy);
    } else if (auto *VecTy = dyn_cast<VectorType>(Ty)) {
        return tcgvFromVectorType(VecTy);
    }
    return mkError("Unhandled type");
}

static Expected<TcgV> mapIntegerConstant(TempAllocationData &TAD,
                                         const ConstantInt *V) {
    auto Tcg = tcgvFromIntegerType(cast<IntegerType>(V->getType()));
    if (!Tcg) {
        return Tcg.takeError();
    }
    Tcg->Name = constantIntToStr(V);
    Tcg->Kind = IrImmediate;
    return TAD.map(V, *Tcg);
}

static Expected<TcgV> mapVectorConstant(TempAllocationData &TAD,
                                        const AnnotationMapTy &Annotations,
                                        const DebugInfoMapTy &DebugInfo,
                                        const Value *V, VectorType *VecTy) {
    auto *Const = dyn_cast<Constant>(V);
    if (!Const) {
        return mkError("Non-constant vector");
    }

    // If the value has an associated name from the debug information, use it.
    StringRef Name = getDebugVarName(DebugInfo, V);

    // Create or find a TcgV
    Expected<TcgV> Tcg = tcgvFromVectorType(VecTy);
    if (!Tcg) {
        return Tcg.takeError();
    }
    Tcg->Name = Name;
    Tcg->HasName = !Name.empty();

    // For constant vectors, make sure all individual elements are mapped
    // Make sure all arguments being splatted are mapped
    Constant *Splat = Const->getSplatValue();
    if (Splat) {
        // Map single splatted value
        //   <32 x i32> splat (i32 255)
        assert(mapIntegerConstant(TAD, cast<ConstantInt>(Splat)));
    } else {
        // Map constant elements of vector where elements differ
        //   <32 x i32> <i32 1, i32 2, ..., i32 16>
        for (unsigned I = 0; I < Tcg->VectorElementCount; ++I) {
            Value *V = Const->getAggregateElement(I);
            assert(mapIntegerConstant(TAD, cast<ConstantInt>(V)));
        }
    }

    return TAD.map(V, *Tcg);
}

// Given a LLVM value, assigns a TcgV by type (integer, pointer, vector).  If
// the given value has already been mapped to a TcgV, return it.
static Expected<TcgV> mapConstant(TempAllocationData &TAD,
                                  const AnnotationMapTy &AnnotationMap,
                                  const DebugInfoMapTy &DebugInfo,
                                  const Value *V) {
    // Return previously mapped value
    auto It = TAD.Map.find(V);
    if (It != TAD.Map.end()) {
        return It->second;
    }

    Type *Ty = V->getType();
    if (auto *ConstInt = dyn_cast<ConstantInt>(V)) {
        return mapIntegerConstant(TAD, ConstInt);
    } else if (isa<VectorType>(Ty)) {
        return mapVectorConstant(TAD, AnnotationMap, DebugInfo, V,
                                 cast<VectorType>(Ty));
    }

    return mkError("Unable to map value ", V);
}

// TODO: DEDUP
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

Error propagateConstantExpressions(CEmitter &C, const Function &F,
                                   const LinearBlocks &Blocks,
                                   const AnnotationMapTy &AnnotationMap,
                                   const DebugInfoMapTy &DebugInfo,
                                   const TcgGlobalMap &TcgGlobals,
                                   TempAllocationData &TAD) {
    SmallVector<Value *, 16> Worklist;
    for (BasicBlock *BB : Blocks) {
        for (Instruction &I : *BB) {
            // Skip all instructions for which all operands have not been
            // mapped, at this point we're only mapping constant expressions, so
            // this is equivalent to all operands being constant expressions.
            bool SkipInstruction = false;
            SmallVector<TcgV, 4> Ops;
            for (Value *V : getOperands(&I)) {
                // Try and map `V` as a constant, or return previously mapped
                // value. At this point any previously mapped value must be an
                // argument to the function.
                Expected<TcgV> T =
                    mapConstant(TAD, AnnotationMap, DebugInfo, V);
                if (!T or T->Kind == IrValue or T->Kind == IrPtr) {
                    // Do break out here, we still need to map all operands,
                    // consider
                    //
                    //   call @func(i32 %nonconst, i32 0).
                    SkipInstruction = true;
                    continue;
                }
                Ops.push_back(*T);
            }
            if (SkipInstruction) {
                continue;
            }

            switch (I.getOpcode()) {
            case Instruction::SExt: {
                auto SExt = cast<SExtInst>(&I);
                if (!SExt->getDestTy()->isIntegerTy()) {
                    continue;
                }
                auto ResLlvmSize = SExt->getDestTy()->getIntegerBitWidth();
                if (ResLlvmSize > 64) {
                    return mkError("Bit widths > 64 are not supported: ");
                }
                TAD.Map[&I] = C.extend(true, Ops[0], ResLlvmSize,
                                       llvmToTcgSize(ResLlvmSize));
            } break;
            case Instruction::ZExt: {
                auto ZExt = cast<ZExtInst>(&I);
                if (!ZExt->getDestTy()->isIntegerTy()) {
                    continue;
                }
                auto ResLlvmSize = ZExt->getDestTy()->getIntegerBitWidth();
                if (ResLlvmSize > 64) {
                    return mkError("Bit widths > 64 are not supported: ");
                }
                TAD.Map[&I] = C.extend(false, Ops[0], ResLlvmSize,
                                       llvmToTcgSize(ResLlvmSize));
            } break;
            case Instruction::Trunc: {
                auto Trunc = cast<TruncInst>(&I);
                if (!Trunc->getDestTy()->isIntegerTy()) {
                    continue;
                }
                TAD.Map[&I] = Ops[0];
            } break;
            case Instruction::Add:
            case Instruction::And:
            case Instruction::AShr:
            case Instruction::LShr:
            case Instruction::Mul:
            case Instruction::UDiv:
            case Instruction::SDiv:
            case Instruction::Or:
            case Instruction::Shl:
            case Instruction::Sub:
            case Instruction::Xor: {
                auto Bin = cast<BinaryOperator>(&I);
                if (!isa<IntegerType>(Bin->getType())) {
                    continue;
                }
                assert(Ops[0].Kind == Ops[1].Kind);
                TAD.Map[&I] = C.binop(Bin->getOpcode(), Ops[0], Ops[1]);
            } break;
            case Instruction::ICmp: {
                auto *ICmp = cast<ICmpInst>(&I);
                assert(Ops[0].Kind == Ops[1].Kind);
                TAD.Map[&I] = C.compare(ICmp->getPredicate(), Ops[0], Ops[1]);
            } break;
            case Instruction::Call: {
                auto *Call = cast<CallInst>(&I);

                // Rule out calls which are marked as returning integer
                // immediates first, then handle specific pseudo instructions.

                Type *RetTy = Call->getType();

                if (auto IntTy = dyn_cast<IntegerType>(RetTy)) {
                    auto It = AnnotationMap.find(Call->getCalledFunction());
                    if (It != AnnotationMap.end() and
                        It->second.isSet(
                            FunctionAnnotation::ReturnsImmediate)) {
                        auto Tcg = tcgvFromIntegerType(IntTy);
                        if (!Tcg) {
                            return Tcg.takeError();
                        }
                        Tcg->Name = getDebugVarName(DebugInfo, Call);
                        Tcg->Kind = IrImmediate;
                        TAD.Map[Call] = *Tcg;
                        continue;
                    }
                }

                switch (getPseudoInstFromCall(Call)) {
                case IdentityMap: {
                    Expected<TcgV> Ret = tcgvFromType(RetTy);
                    if (!Ret) {
                        return Ret.takeError();
                    }
                    Ret->ConstantExpression = true;
                    Ret->Name = Ops[0].Name;
                    TAD.Map[&I] = *Ret;
                } break;
                case PtrAdd: {
                    TcgV Ret = Ops[0];
                    C.ptrAdd(Ret, Ops[0], Ops[1]);
                    TAD.Map[&I] = Ret;
                } break;
                case Movcond: {
                    auto LlvmPred = static_cast<ICmpInst::Predicate>(
                        cast<ConstantInt>(Call->getOperand(0))->getZExtValue());
                    const TcgV Cond = C.compare(LlvmPred, Ops[1], Ops[2]);
                    TAD.Map[&I] = C.ternary(Cond, Ops[3], Ops[4]);
                } break;
                case AccessGlobalArray: {
                    const uint64_t TypeIndex =
                        cast<ConstantInt>(Call->getArgOperand(0))
                            ->getZExtValue();
                    const uint64_t Offset =
                        cast<ConstantInt>(Call->getArgOperand(1))
                            ->getZExtValue();
                    assert(TypeIndex < TcgGlobals.size());
                    auto It = TcgGlobals[TypeIndex].find(Offset);
                    assert(It != TcgGlobals[TypeIndex].end());
                    const TcgGlobal Global = It->second;
                    if (Ops[2].Kind != IrImmediate) {
                        return mkError(
                            "Global array access with non-immediate index");
                    }
                    auto Code = Global.Code.str() + "[" + getName(Ops[2]) + "]";
                    TAD.Map[&I] = TcgV::makeConstantExpression(
                        Code, llvmToTcgSize(Global.Size), Global.Size, IrValue);
                } break;
                case AccessGlobalValue: {
                    const uint64_t TypeIndex =
                        cast<ConstantInt>(Call->getArgOperand(0))
                            ->getZExtValue();
                    const uint64_t Offset =
                        cast<ConstantInt>(Call->getArgOperand(1))
                            ->getZExtValue();
                    assert(TypeIndex < TcgGlobals.size());
                    auto It = TcgGlobals[TypeIndex].find(Offset);
                    assert(It != TcgGlobals[TypeIndex].end());
                    const TcgGlobal Global = It->second;
                    TAD.Map[&I] = TcgV::makeConstantExpression(
                        Global.Code.str(), llvmToTcgSize(Global.Size),
                        Global.Size, IrValue);
                } break;
                default:
                    continue;
                }
            } break;
            default:
                continue;
            }
        }
    }
    return Error::success();
}
