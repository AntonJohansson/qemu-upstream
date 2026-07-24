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
#include "DebugInfo.h"
#include "Error.h"
#include "FunctionAnnotation.h"
#include "PseudoInst.h"
#include "TcgEmit.h"
#include "TcgType.h"
#include "ValueMapping.hpp"
#include "backend/LinearizeBlocks.h"
#include "llvm-compat.h"

#include <llvm/ADT/PostOrderIterator.h>
#include <llvm/ADT/SmallBitVector.h>
#include <llvm/ADT/StringRef.h>
#include <llvm/ADT/StringSet.h>
#include <llvm/Analysis/CallGraph.h>
#include <llvm/IR/BasicBlock.h>
#include <llvm/IR/Constants.h>
#include <llvm/IR/DerivedTypes.h>
#include <llvm/IR/Function.h>
#include <llvm/IR/GlobalValue.h>
#include <llvm/IR/GlobalVariable.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/IntrinsicInst.h>
#include <llvm/IR/Intrinsics.h>
#include <llvm/IR/Module.h>
#include <llvm/Support/Debug.h>
#include <llvm/Support/FormatVariadic.h>
#include <llvm/Support/raw_ostream.h>

#define DEBUG_TYPE "map-tcg-ops"

using namespace llvm;

// Wrapper class around a TcgV to cast it to/from 32-/64-bit
class TcgSizeAdapter {
    TcgEmitter &Tcg;
    const TcgV Orig;
    TcgV Adapted;

  public:
    TcgSizeAdapter(TcgEmitter &Tcg, const TcgV Orig) : Tcg(Tcg), Orig(Orig) {}

    const TcgV get(uint32_t Size) {
        if (Orig.Kind == IrImmediate or (Orig.TcgSize == Size)) {
            return Orig;
        } else if (Adapted.Kind == IrInvalid) {
            initAdapted(Size);
        }
        return Adapted;
    }

  private:
    void initAdapted(uint32_t Size) {
        assert(Adapted.Kind == IrInvalid);
        assert((Size == 32 and Orig.TcgSize == 64) or
               (Size == 64 and Orig.TcgSize == 32));

        Adapted = TcgV::makeTemp(Size, Orig.LlvmSize, Orig.Kind);
        Tcg.defineNewTemp(Adapted);
        if (Size == 32) {
            Tcg.genExtrlI64I32(Adapted, Orig);
        } else {
            Tcg.genExtuI32I64(Adapted, Orig);
        }
    }
};

enum class LabelKind : uint8_t {
    Tcg,
    If,
    Else,
    Merge,
};

struct LabelInfo {
    LabelKind Kind;
    TcgV Label;
};

class Mapper {
    TcgEmitter &Tcg;
    llvm::DenseMap<const Value *, TcgV> Map;
    llvm::DenseMap<const BasicBlock *, LabelInfo> Labels;

    // Keep track of whether a TcgV has been defined already, or not
    SmallBitVector HasBeenDefined;

    const TempAllocationData &TAD;
    const DebugInfoMapTy &DebugInfo;

  public:
    Mapper(TcgEmitter &Tcg, const TcgGlobalMap &TcgGlobals, const Module &M,
           const TempAllocationData &TAD, const DebugInfoMapTy &DebugInfo)
        : Tcg(Tcg), TAD(TAD), DebugInfo(DebugInfo) {
        // Default to size of previously mapped TcgVs
        HasBeenDefined.resize(TAD.Map.size());
    }

    bool hasBeenDefined(const TcgV &V) { return HasBeenDefined[V.Id]; }

    void define(const TcgV &V) { HasBeenDefined.set(V.Id); }

    Expected<TcgV> getMapped(const Value *V) {
        auto It = Map.find(V);
        if (It != Map.end()) {
            return It->second;
        }
        return mkError("Value not mapped");
    }

    Expected<SmallVector<TcgV, 6>> mapPseudoInstArgs(PseudoInst Inst,
                                                     CallInst *Call) {
        SmallVector<TcgV, 6> Ret;
        ArrayRef<PseudoInstArg> Types = pseudoInstArgTypes(Inst);
        assert(Call->arg_size() == Types.size());
        for (int i = 0; i < Types.size(); ++i) {
            Value *Arg = Call->getArgOperand(i);
            switch (Types[i]) {
            case ArgAny: {
                Expected<TcgV> V = mapAndEmit(Arg);
                if (!V) {
                    return V.takeError();
                }
                Ret.push_back(V.get());
            } break;
            case ArgInt: {
                Expected<TcgV> V = mapAndEmit(Arg);
                if (!V) {
                    return V.takeError();
                }
                assert(V.get().Kind == IrValue or V.get().Kind == IrImmediate);
                Ret.push_back(V.get());
            } break;
            case ArgVec: {
                Expected<TcgV> V = mapAndEmit(Arg);
                if (!V) {
                    return V.takeError();
                }
                assert(V.get().Kind == IrPtrToOffset);
                Ret.push_back(V.get());
            } break;
            case ArgPtr: {
                Expected<TcgV> V = mapAndEmit(Arg);
                if (!V) {
                    return V.takeError();
                }
                assert(V.get().Kind == IrPtr or V.get().Kind == IrPtrToOffset);
                Ret.push_back(V.get());
            } break;
            case ArgLabel: {
                const TcgV V = mapTcgLabel(cast<BasicBlock>(Arg));
                Ret.push_back(V);
            } break;
            case ArgVoid: {
                // Nothing, this type is used for return values
            } break;
            }
        }
        return Ret;
    }

    LabelInfo mapBbAndEmit(BasicBlock *BB, LabelKind Kind = LabelKind::Tcg) {
        auto It = Labels.find(BB);
        if (It == Labels.end()) {
            TcgV Label = TcgV::makeLabel();
            if (Kind == LabelKind::Tcg) {
                Tcg.defineNewTemp(Label);
            }
            return Labels.try_emplace(BB, LabelInfo{Kind, Label}).first->second;
        }
        return It->second;
    }

    TcgV mapTcgLabel(BasicBlock *BB) {
        const LabelInfo LI = mapBbAndEmit(BB);
        assert(LI.Kind == LabelKind::Tcg);
        return LI.Label;
    }

    Expected<TcgV> mapAndEmit(const Value *V, bool ForceNondef = false) {
        auto Mapped = getMapped(V);
        if (Mapped) {
            return Mapped.get();
        }

        auto It = TAD.Map.find(V);
        // LLVM value should have been assigned a TcgV by the TcgTmpAllocator
        assert(It != TAD.Map.end());
        TcgV T = It->second;

        (void)DebugInfo;
        if (T.Id >= HasBeenDefined.size()) {
            HasBeenDefined.resize(T.Id + 1);
        }

        if (!isa<Argument>(V) and !HasBeenDefined[T.Id] and
            (!TAD.hasReturnValue() or T != TAD.ReturnValue) and
            !T.ConstantExpression and T.Kind != IrImmediate) {
            if (!ForceNondef) {
                HasBeenDefined.set(T.Id);
                Tcg.defineNewTemp(T);
            }
        }

        // Logic for emitted TCG corresponding to constant LLVM vectors, two
        // cases are handled, splatted values
        //
        //   <NxiM> <iM 1, iM 1, ..., iM 1>
        //
        // and vectors where elements differ
        //
        //   <NxiM> <iM 1, iM 2, ..., iM 16>
        //
        // For the latter case, attemt to emit it as a constant splatted
        // vector with a larger size by combining adjacent elements. This
        // is an optimization as initialzing a constant vector with different
        // elements is expensive compared to splatting.
        auto ConstV = dyn_cast<Constant>(V);
        if (ConstV and V->getType()->isVectorTy()) {
            Constant *Splat = ConstV->getSplatValue();
            if (Splat) {
                // Constant splatted vector
                auto It = TAD.Map.find(Splat);
                assert(It != TAD.Map.end());
                auto Size = TcgV::makeImmediate(
                    Twine(vectorSizeInBytes(T)).str(), 64, 64);
                Tcg.genVecMemset(T, It->second, Size);
            } else {
                // Constant non-splatted vector, attempt to combine elements
                // to make it splattable.
                SmallVector<uint64_t, 16> Ints;

                // Copy over elements to a vector
                for (unsigned I = 0; I < T.VectorElementCount; ++I) {
                    Constant *Element = ConstV->getAggregateElement(I);
                    uint64_t Value = Element->getUniqueInteger().getZExtValue();
                    Ints.push_back(Value);
                }

                // When combining adjacent elements, the maximum size supported
                // by TCG is 64-bit.  MaxNumElements is the maximum amount of
                // elements to attempt to merge
                size_t PatternLen = 0;
                unsigned MaxNumElements = 8 * sizeof(uint64_t) / T.LlvmSize;
                for (unsigned N = MaxNumElements; N > 1; N /= 2) {
                    // Attempt to combine N elements by checking if the first
                    // N elements tile the vector.
                    bool Match = true;
                    for (unsigned J = 0; J < T.VectorElementCount; ++J) {
                        if (Ints[J % N] != Ints[J]) {
                            Match = false;
                            break;
                        }
                    }
                    // If tiling succeeded, break out
                    if (Match) {
                        PatternLen = N;
                        break;
                    }
                }

                if (PatternLen > 0) {
                    // Managed to tile vector with splattable element, compute
                    // final splattable value
                    uint64_t Value = 0;
                    for (unsigned I = 0; I < PatternLen; ++I) {
                        Value |= Ints[I] << I * T.LlvmSize;
                    }
                    auto Splat =
                        TcgV::makeImmediate(Twine(Value).str(), 64, 64);
                    auto Size = TcgV::makeImmediate(
                        Twine(vectorSizeInBytes(T)).str(), 64, 64);
                    Tcg.genVecMemset(T, Splat, Size);
                } else {
                    // Tiling failed, fall back to emitting an array copy from
                    // C to a gvec vector.
                    SmallVector<TcgV, 16> Arr;
                    for (unsigned I = 0; I < T.VectorElementCount; ++I) {
                        Constant *Element = ConstV->getAggregateElement(I);
                        auto It = TAD.Map.find(Element);
                        assert(It != TAD.Map.end());
                        Arr.push_back(It->second);
                    }
                    Tcg.genVecArrSplat(T, Arr);
                }
            }
        }

        return Map.try_emplace(V, It->second).first->second;
    }

    Expected<TcgV> mapCondAndEmit(Value *V, uint32_t TcgSize,
                                  uint32_t LlvmSize) {
        auto Mapped = getMapped(V);
        if (Mapped) {
            assert(Mapped.get().LlvmSize == 1);
            return Mapped.get();
        }

        auto It = TAD.Map.find(const_cast<Value *>(V));
        if (It == TAD.Map.end()) {
            return mkError("Unable to map cond: ", V);
        }

        const TcgV T = It->second;
        if (T.Id >= HasBeenDefined.size()) {
            HasBeenDefined.resize(T.Id + 1);
        }
        if (!HasBeenDefined[T.Id] and !T.ConstantExpression and
            (!TAD.hasReturnValue() or T != TAD.ReturnValue)) {
            HasBeenDefined.set(T.Id);
            Tcg.defineNewTemp(T);
        }
        return Map.try_emplace(V, It->second).first->second;
    }
};

struct TranslatedFunction {
    StringRef Name;
    std::string Decl;
    std::string Code;
    std::string DispatchCode;
    bool IsHelper;
    bool HasVectorTemporaries;
};

static void ensureSignBitIsSet(TcgEmitter &Tcg, const TcgV &T) {
    if (T.LlvmSize == T.TcgSize or T.Kind != IrValue) {
        return;
    }
    Tcg.genExtract(true, T, T, TcgV::makeImmediate("0", T.TcgSize, T.LlvmSize),
                   TcgV::makeImmediate(Twine((int)T.LlvmSize).str(), T.TcgSize,
                                       T.LlvmSize));
}

static Expected<TcgV> mapCallReturnValue(Mapper &Mapper, CallInst *Call,
                                         bool CallToDecl = false) {
    // Only map return value if it has > 0 uses.  Destination values of call
    // instructions are the only ones which LLVM will not remove if unused.
    if (Call->getType()->isVoidTy() or Call->getNumUses() == 0) {
        return mkError("Invalid return type", Call);
    }
    return Mapper.mapAndEmit(Call, CallToDecl);
}

static Instruction::BinaryOps mapPseudoInstToOpcode(PseudoInst Inst) {
    switch (Inst) {
    case VecAddScalar:
    case VecAddStore:
    case VecAddScalarStore:
        return Instruction::Add;
    case VecSubScalar:
    case VecSubStore:
    case VecSubScalarStore:
        return Instruction::Sub;
    case VecMulScalar:
    case VecMulStore:
    case VecMulScalarStore:
        return Instruction::Mul;
    case VecXorScalar:
    case VecXorStore:
    case VecXorScalarStore:
        return Instruction::Xor;
    case VecOrScalar:
    case VecOrStore:
    case VecOrScalarStore:
        return Instruction::Or;
    case VecAndScalar:
    case VecAndStore:
    case VecAndScalarStore:
        return Instruction::And;
    case VecShlScalar:
    case VecShlStore:
    case VecShlScalarStore:
        return Instruction::Shl;
    case VecLShrScalar:
    case VecLShrStore:
    case VecLShrScalarStore:
        return Instruction::LShr;
    case VecAShrScalar:
    case VecAShrStore:
    case VecAShrScalarStore:
        return Instruction::AShr;
    default:
        abort();
    }
}

static bool translatePseudoInstCall(CEmitter &C, TcgEmitter &Tcg,
                                    CallInst *Call, PseudoInst PInst,
                                    Mapper &Mapper,
                                    const TcgGlobalMap &TcgGlobals) {
    Expected<SmallVector<TcgV, 6>> MaybeArgs =
        Mapper.mapPseudoInstArgs(PInst, Call);
    if (!MaybeArgs) {
        return false;
    }
    SmallVector<TcgV, 6> Args = std::move(*MaybeArgs);

    switch (PInst) {
    case IdentityMap: {
        // Nothing to do
    } break;
    case GetPC: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        SmallVector<TcgV, 1> IArgs;
        IArgs.push_back(MaybeRes.get());
        Tcg.genCallHelper("helper_getpc", IArgs.begin(), IArgs.end());
    } break;
    case PtrAdd: {
        assert(Args[0].Kind == IrPtr or Args[0].Kind == IrPtrToOffset);
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        if (Args[0].Kind == IrPtr) {
            Tcg.genAddPtr(*MaybeRes, Args[0], Args[1]);
        } else {
            assert(Args[1].Kind == IrValue);
            Tcg.genValueToPtr(*MaybeRes, Args[1]);
            Tcg.genAddPtr(*MaybeRes, *MaybeRes, Args[0]);
            Tcg.genAddPtr(*MaybeRes, *MaybeRes, Tcg.getGlobalEnv());
        }
    } break;
    case Brcond: {
        auto LlvmPred = static_cast<ICmpInst::Predicate>(
            cast<ConstantInt>(Call->getOperand(0))->getZExtValue());
        Tcg.genBrcond(LlvmPred, Args[1], Args[2], Args[3]);
        if (!Call->hasMetadata("fallthrough")) {
            Tcg.genBr(Args[4]);
        }
    } break;
    case Movcond: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        auto LlvmPred = static_cast<ICmpInst::Predicate>(
            cast<ConstantInt>(Call->getOperand(0))->getZExtValue());
        if (CmpInst::isSigned(LlvmPred)) {
            ensureSignBitIsSet(Tcg, Args[1]);
            ensureSignBitIsSet(Tcg, Args[2]);
        }
        Tcg.genMovcond(LlvmPred, *MaybeRes, Args[1], Args[2], Args[3], Args[4]);
    } break;
    case VecSplat: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        Tcg.genVecSplat(*MaybeRes, Args[0]);
    } break;
    case VecNot: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        Tcg.genVecNot(*MaybeRes, Args[0]);
    } break;
    case VecNotStore: {
        Tcg.genVecNot(Args[0], Args[1]);
    } break;
    case VecAddScalar:
    case VecSubScalar:
    case VecMulScalar:
    case VecXorScalar:
    case VecOrScalar:
    case VecAndScalar:
    case VecShlScalar:
    case VecLShrScalar:
    case VecAShrScalar: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        auto Opcode = mapPseudoInstToOpcode(PInst);
        Tcg.genVecBinOp(Opcode, *MaybeRes, Args[0], Args[1]);
    } break;
    case VecAddStore:
    case VecSubStore:
    case VecMulStore:
    case VecXorStore:
    case VecOrStore:
    case VecAndStore:
    case VecShlStore:
    case VecLShrStore:
    case VecAShrStore:
    case VecAddScalarStore:
    case VecSubScalarStore:
    case VecMulScalarStore:
    case VecXorScalarStore:
    case VecOrScalarStore:
    case VecAndScalarStore:
    case VecShlScalarStore:
    case VecLShrScalarStore:
    case VecAShrScalarStore: {
        auto Opcode = mapPseudoInstToOpcode(PInst);
        Tcg.genVecBinOp(Opcode, Args[0], Args[1], Args[2]);
    } break;
    case VecSignedSatAddStore: {
        Tcg.genVecSignedSatAdd(Args[0], Args[1], Args[2]);
    } break;
    case VecSignedSatSubStore: {
        Tcg.genVecSignedSatSub(Args[0], Args[1], Args[2]);
    } break;
    case VecSelectStore: {
        Tcg.genVecBitsel(Args[0], Args[1], Args[2], Args[3]);
    } break;
    case VecAbsStore: {
        Tcg.genAbs(Args[0], Args[1]);
    } break;
    case VecSignedMaxStore: {
        Tcg.genVecSignedMax(Args[0], Args[1], Args[2]);
    } break;
    case VecUnsignedMaxStore: {
        Tcg.genVecUnsignedMax(Args[0], Args[1], Args[2]);
    } break;
    case VecSignedMinStore: {
        Tcg.genVecSignedMin(Args[0], Args[1], Args[2]);
    } break;
    case VecUnsignedMinStore: {
        Tcg.genVecUnsignedMin(Args[0], Args[1], Args[2]);
    } break;
    case VecTruncStore: {
        uint8_t DstElementBits =
            cast<ConstantInt>(Call->getOperand(0))->getZExtValue();
        Tcg.genVecTrunc(DstElementBits, Args[1], Args[2]);
    } break;
    case VecCompare: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        auto LlvmPred = static_cast<ICmpInst::Predicate>(
            cast<ConstantInt>(Call->getOperand(0))->getZExtValue());
        Tcg.genVecCmp(MaybeRes.get(), LlvmPred, Args[1], Args[2]);
    } break;
    case VecWideCondBitsel: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        Tcg.genVecBitsel(MaybeRes.get(), Args[0], Args[1], Args[2]);
        break;
    } break;
    case VecWideCondBitselStore: {
        Tcg.genVecBitsel(Args[0], Args[1], Args[2], Args[3]);
        break;
    } break;
    case GuestLoad: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        uint8_t Sign = cast<ConstantInt>(Call->getOperand(1))->getZExtValue();
        uint8_t Size = cast<ConstantInt>(Call->getOperand(2))->getZExtValue();
        uint8_t Endianness =
            cast<ConstantInt>(Call->getOperand(3))->getZExtValue();
        std::string MemOpStr = "";
        raw_string_ostream MemOpStream(MemOpStr);
        MemOpStream << "MO_" << (int)8 * Size;
        switch (Endianness) {
        case 0:
            break; // do nothing
        case 1:
            MemOpStream << " | MO_LE";
            break;
        case 2:
            MemOpStream << " | MO_BE";
            break;
        default:
            abort();
        }
        switch (Sign) {
        case 0:
            break;
        case 1:
            MemOpStream << " | MO_SIGN";
            break;
        default:
            abort();
        }
        Tcg.genGuestLoad(*MaybeRes, Tcg.materialize(Args[0]),
                         MemOpStream.str().c_str());
    } break;
    case GuestStore: {
        uint8_t Size = cast<ConstantInt>(Call->getOperand(2))->getZExtValue();
        uint8_t Endianness =
            cast<ConstantInt>(Call->getOperand(3))->getZExtValue();
        std::string MemOpStr = "MO_";
        raw_string_ostream MemOpStream(MemOpStr);
        switch (Endianness) {
        case 0:
            break; // do nothing
        case 1:
            MemOpStream << "LE";
            break;
        case 2:
            MemOpStream << "BE";
            break;
        default:
            abort();
        }
        // Always unsigned for stores
        MemOpStream << "U";
        switch (Size) {
        case 1:
            MemOpStream << "B";
            break;
        case 2:
            MemOpStream << "W";
            break;
        case 4:
            MemOpStream << "L";
            break;
        case 8:
            MemOpStream << "Q";
            break;
        default:
            abort();
        }
        Tcg.genGuestStore(Args[0], Args[1], MemOpStream.str().c_str());
    } break;
    case Exception: {
        // Map and adapt arguments to the call
        SmallVector<TcgV, 8> IArgs;
        for (auto Arg : Args) {
            IArgs.push_back(Tcg.materialize(Arg));
        }
        Tcg.genCallHelper("helper_raise_exception", IArgs.begin(), IArgs.end());
    } break;
    default:
        // unmapped pseudo inst
        return false;
    }
    return true;
}

static bool translateIntrinsicCall(TcgEmitter &Tcg, CallInst *Call, Function *F,
                                   const SmallVector<TcgV, 4> &Args,
                                   Mapper &Mapper) {
    switch (F->getIntrinsicID()) {
    case Intrinsic::abs: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        Tcg.genAbs(*MaybeRes, Args[0]);
    } break;
    case Intrinsic::smax: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        Tcg.genVecSignedMax(*MaybeRes, Args[0], Args[1]);
    } break;
    case Intrinsic::smin: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        Tcg.genVecSignedMin(*MaybeRes, Args[0], Args[1]);
    } break;
    case Intrinsic::umax: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        Tcg.genVecUnsignedMax(*MaybeRes, Args[0], Args[1]);
    } break;
    case Intrinsic::umin: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        Tcg.genVecUnsignedMin(*MaybeRes, Args[0], Args[1]);
    } break;
    case Intrinsic::sadd_sat: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        Tcg.genVecSignedSatAdd(*MaybeRes, Args[0], Args[1]);
    } break;
    case Intrinsic::ssub_sat: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        Tcg.genVecSignedSatSub(*MaybeRes, Args[0], Args[1]);
    } break;
    case Intrinsic::usub_sat: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        if (Args[0].Kind == IrPtrToOffset) {
            Tcg.genVecUnsignedSatSub(*MaybeRes, Args[0], Args[1]);
        } else {
            Tcg.genUnsignedSatSub(*MaybeRes, Args[0], Args[1]);
        }
    } break;
    case Intrinsic::ctlz: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        if (Args[0].Kind == IrPtrToOffset) {
            // no gvec equivalent to clzi
            return false;
        }
        Tcg.genCountLeadingZeros(*MaybeRes, Args[0]);
    } break;
    case Intrinsic::cttz: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        if (Args[0].Kind == IrPtrToOffset) {
            // no gvec equivalent to ctti
            return false;
        }
        Tcg.genCountTrailingZeros(*MaybeRes, Args[0]);
    } break;
    case Intrinsic::ctpop: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        if (Args[0].Kind == IrPtrToOffset) {
            // no gvec equivalent to ctpop
            return false;
        }
        Tcg.genCountOnes(*MaybeRes, Args[0]);
    } break;
    case Intrinsic::bswap: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        Tcg.genByteswap(*MaybeRes, Args[0]);
    } break;
    case Intrinsic::fshl: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        Tcg.genFunnelShl(*MaybeRes, Args[0], Args[1], Args[2]);
    } break;
    case Intrinsic::bitreverse: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        Tcg.genBitreverse(*MaybeRes, Args[0]);
    } break;
    case Intrinsic::memcpy: {
        Tcg.genVecMemcpy(Args[0], Args[1], Args[2]);
    } break;
    case Intrinsic::memset: {
        Tcg.genVecMemset(Args[0], Args[1], Args[2]);
    } break;
    default:
        // Unhandled LLVM intrinsic
        return false;
    }
    return true;
}

Error mapTcgOperations(const Function *F, const LinearBlocks &Blocks,
                       const TcgGlobalMap &TcgGlobals,
                       const AnnotationMapTy &AnnotationMap,
                       const DebugInfoMapTy &DebugInfo,
                       const SmallPtrSet<Function *, 16> HasTranslatedFunction,
                       const TempAllocationData &TAD, TcgEmitter &Tcg,
                       CEmitter &C) {
    Mapper Mapper(Tcg, TcgGlobals, *F->getParent(), TAD, DebugInfo);
    for (auto *BB : Blocks) {
        // Set label if not first basic block
        if (BB != &F->getEntryBlock()) {
            const TcgV Label = Mapper.mapTcgLabel(BB);
            Tcg.genSetLabel(Label);
        }

        // Emit TCG generators for the current BB
        for (Instruction &I : *BB) {
            if (TAD.Map.lookup(&I).Kind == IrImmediate or
                TAD.Map.lookup(&I).ConstantExpression) {
                continue;
            }

            switch (I.getOpcode()) {
            case Instruction::Alloca: {
                auto Alloca = cast<AllocaInst>(&I);
                Expected<TcgV> Res = Mapper.mapAndEmit(Alloca);
                if (!Res) {
                    return Res.takeError();
                }
            } break;
            case Instruction::Br: {
                // We need to keep the BB of the true branch alive
                // so that we can iterate over the CFG as usual
                // using LLVM. Or custom "opcode" @brcond is not an
                // actual branch, so LLVM does not understand that
                // we can branch to the true branch.
                //
                // For this reason we emit an extra dead branch
                // to the true branch, and tag it as dead using
                // metadata. The backend can later check that if
                // this metadata is present and ignore the branch.
                if (I.hasMetadata("dead-branch")) {
                    break;
                }

                auto Branch = cast<BranchInst>(&I);
                if (Branch->isConditional()) {
                    assert(Branch->getNumSuccessors() == 2);
                    Expected<TcgV> Condition =
                        Mapper.mapCondAndEmit(Branch->getCondition(), 32, 1);
                    if (!Condition)
                        return mkError("couldn't map brcond condition ",
                                       Branch->getCondition());
                    const TcgV CCondition = Tcg.materialize(Condition.get());
                    const TcgV True =
                        Mapper.mapTcgLabel(Branch->getSuccessor(0));
                    const TcgV False =
                        Mapper.mapTcgLabel(Branch->getSuccessor(1));

                    // Jump if condition is != 0
                    auto Zero = TcgV::makeImmediate("0", CCondition.TcgSize, 1);
                    Tcg.genBrcond(CmpInst::Predicate::ICMP_NE, CCondition, Zero,
                                  True);
                    Tcg.genBr(False);
                } else {
                    const TcgV Label =
                        Mapper.mapTcgLabel(Branch->getSuccessor(0));
                    Tcg.genBr(Label);
                }
            } break;
            case Instruction::SExt: {
                auto SExt = cast<SExtInst>(&I);

                Expected<TcgV> SrcVal = Mapper.mapAndEmit(SExt->getOperand(0));
                if (!SrcVal) {
                    return mkError("Couldn't map value ", SExt->getOperand(0));
                }
                if (SrcVal.get().Kind == IrPtrToOffset) {
                    Expected<TcgV> Res = Mapper.mapAndEmit(&I);
                    if (!Res) {
                        return Res.takeError();
                    }
                    // TODO(anjo): Hack
                    Tcg.genVecSext(Res.get().LlvmSize, Res.get(), SrcVal.get());
                } else {
                    Expected<TcgV> Res = Mapper.mapAndEmit(&I);
                    if (!Res) {
                        return Res.takeError();
                    }
                    if (Res.get().LlvmSize < 32) {
                        return mkError("sext to unsupported size: ", &I);
                    }
                    if (SrcVal.get().Kind == IrPtrToOffset) {
                        return mkError("sext on vector type not supported: ",
                                       &I);
                    }
                    if (SrcVal.get().LlvmSize > 1 and
                        SrcVal.get().LlvmSize < 32) {
                        // TODO: Here we are using the fact that we
                        // support (16,64), (8,64). Also, move to TcgEmit
                        auto FuncStr =
                            Twine("tcg_gen_ext")
                                .concat(std::to_string(SrcVal.get().LlvmSize))
                                .concat("s_i")
                                .concat(std::to_string(Res.get().TcgSize))
                                .str();
                        auto ASrcVal = TcgSizeAdapter(Tcg, SrcVal.get());
                        Tcg.emitCallTcg(
                            FuncStr,
                            {Res.get(), ASrcVal.get(Res.get().TcgSize)});
                    } else if (SrcVal.get().LlvmSize == 1 and
                               Res.get().TcgSize == 32) {
                        Tcg.genMov(Res.get(), SrcVal.get());
                    } else {
                        Tcg.genExtI32I64(Res.get(), SrcVal.get());
                    }
                }
            } break;
            case Instruction::ZExt: {
                auto ZExt = cast<ZExtInst>(&I);

                Expected<TcgV> SrcVal = Mapper.mapAndEmit(ZExt->getOperand(0));
                if (!SrcVal)
                    return mkError("Couldn't map value ", ZExt->getOperand(0));

                auto *DestTy = ZExt->getDestTy();
                if (DestTy->isIntegerTy()) {
                    const uint32_t ResLlvmSize =
                        cast<IntegerType>(DestTy)->getIntegerBitWidth();
                    const uint32_t ResTcgSize = llvmToTcgSize(ResLlvmSize);
                    if (ResLlvmSize > 64) {
                        return mkError("Invalid size: ", &I);
                    }
                    const uint32_t SrcLlvmSize = SrcVal.get().LlvmSize;
                    const uint32_t SrcTcgSize = SrcVal.get().TcgSize;

                    Expected<TcgV> Res = Mapper.mapAndEmit(&I);
                    if (!Res) {
                        return Res.takeError();
                    }
                    if (SrcTcgSize == ResTcgSize) {
                        Tcg.genMov(Res.get(), SrcVal.get());
                    } else if (SrcTcgSize > Res.get().TcgSize and
                               SrcLlvmSize == 1) {
                        // Paradoxically we may need to emit an extract
                        // instruction for when a zero extension is requested.
                        // This is to account for the fact that "booleans" in
                        // tcg can be both 64- and 32-bit. So for instance zext
                        // i1 -> i32, here i1 may actually be 64-bit.
                        Tcg.genExtrlI64I32(Res.get(), SrcVal.get());
                    } else {
                        Tcg.genExtuI32I64(Res.get(), SrcVal.get());
                    }
                } else if (DestTy->isVectorTy()) {
                    Expected<TcgV> Res = Mapper.mapAndEmit(&I);
                    if (!Res) {
                        return Res.takeError();
                    }
                    // TODO(anjo): Hack
                    Tcg.genVecZext(Res.get().LlvmSize, Res.get(), SrcVal.get());
                } else {
                    return mkError("Invalid TcgSize!");
                }
            } break;
            case Instruction::Trunc: {
                auto Trunc = cast<TruncInst>(&I);

                Expected<TcgV> SrcVal = Mapper.mapAndEmit(Trunc->getOperand(0));
                if (!SrcVal) {
                    return mkError("Couldn't map value ", Trunc->getOperand(0));
                }

                Expected<TcgV> Res = Mapper.mapAndEmit(&I);
                if (!Res) {
                    return Res.takeError();
                }
                if (Res.get().Kind == IrValue) {
                    if (SrcVal.get().TcgSize == 64) {
                        if (Res.get().LlvmSize == 32) {
                            // 64 -> 32
                            Tcg.genExtrlI64I32(Res.get(), SrcVal.get());
                        } else {
                            // 64 -> 16,8,1
                            TcgV MRes = Res.get();
                            TcgV MSrc = SrcVal.get();
                            auto Offset = TcgV::makeImmediate("0", MRes.TcgSize,
                                                              MRes.LlvmSize);
                            auto Size = TcgV::makeImmediate(
                                Twine((int)MRes.LlvmSize).str(), MRes.TcgSize,
                                MRes.LlvmSize);
                            auto Temp = TcgV::makeTemp(64, 64, IrValue);
                            Tcg.defineNewTemp(Temp);
                            Tcg.genExtract(false, Temp, MSrc, Offset, Size);
                            Tcg.genExtrlI64I32(MRes, Temp);
                        }
                    } else if (SrcVal.get().TcgSize == 32) {
                        // 32 -> 16,8,1
                        // 16 -> 8,1
                        //  8 -> 1
                        TcgV MRes = Res.get();
                        TcgV MSrc = SrcVal.get();
                        auto Offset = TcgV::makeImmediate("0", MRes.TcgSize,
                                                          MRes.LlvmSize);
                        auto Size =
                            TcgV::makeImmediate(Twine((int)MRes.LlvmSize).str(),
                                                MRes.TcgSize, MRes.LlvmSize);
                        Tcg.genExtract(false, MRes, MSrc, Offset, Size);
                    } else {
                        return mkError("Invalid TcgSize!");
                    }
                } else if (Res.get().Kind == IrPtrToOffset) {
                    // TODO(anjo): Hack
                    Tcg.genVecTrunc(Res.get().LlvmSize, Res.get(),
                                    SrcVal.get());
                } else {
                    return mkError("Invalid TcgSize!");
                }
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
                // Check we are working on integers
                Expected<TcgV> MaybeOp1 = Mapper.mapAndEmit(Bin->getOperand(0));
                if (!MaybeOp1) {
                    return MaybeOp1.takeError();
                }
                Expected<TcgV> MaybeOp2 = Mapper.mapAndEmit(Bin->getOperand(1));
                if (!MaybeOp2) {
                    return MaybeOp2.takeError();
                }
                TcgV Op1 = MaybeOp1.get();
                TcgV Op2 = MaybeOp2.get();

                // Swap operands if the first op. is an immediate
                // and the operator is commutative
                if (Op1.Kind == IrImmediate and Op2.Kind != IrImmediate and
                    Bin->isCommutative()) {
                    std::swap(Op1, Op2);
                }

                if (isa<IntegerType>(Bin->getType())) {
                    Expected<TcgV> Res = Mapper.mapAndEmit(Bin);
                    if (!Res) {
                        return mkError("couldn't map binary op res", &I);
                    }

                    // Adapt sizes to account for boolean values, with
                    // LlvmSize == 1 and TcgSize == 32 or 64.
                    //
                    // Also materialize both arguments to skip trivial
                    // sanity checks found in tcg_gen_[op]i*() since e.g.
                    // LLVM wouldn't leave an add instruction with a 0
                    // operand.  This is also important to handle situations
                    // such as
                    //
                    //   TCGv_i32 tmp = tcg_temp_new_i32();
                    //   tcg_gen_shli_i32(tmp, src, arg);
                    //   tcg_gen_movcond_i32(TCG_COND_GTU, res
                    //                       tcg_constant_i32(arg),
                    //                       tcg_constant_i32(31),
                    //                       tcg_constant_i32(0),
                    //                       tmp);
                    //
                    // where LLVM might produce an "unsafe" operation and
                    // only guard it afterwards with a conditional move.
                    //
                    // TODO: Emitting
                    //
                    //    if (arg > 31) {
                    //        tcg_gen_movi(res, 0);
                    //    } else {
                    //        tcg_gen_[op]i*(res, src, arg);
                    //    }
                    //
                    // is feasible with some help from canoncializeIR().
                    TcgSizeAdapter AOp1(Tcg, Tcg.materialize(Op1));
                    TcgSizeAdapter AOp2(Tcg, Tcg.materialize(Op2));

                    const uint32_t ResSize = Res.get().TcgSize;
                    Tcg.genBinOp(Res.get(), Bin->getOpcode(), AOp1.get(ResSize),
                                 AOp2.get(ResSize));
                } else if (isa<VectorType>(Bin->getType())) {
                    Expected<TcgV> Res = Mapper.mapAndEmit(Bin);
                    if (!Res) {
                        return Res.takeError();
                    }
                    assert(Res.get().Kind == IrPtrToOffset);
                    Tcg.genVecBinOp(Bin->getOpcode(), Res.get(), Op1, Op2);
                }
            } break;
            case Instruction::Call: {
                auto Call = cast<CallInst>(&I);
                Function *F = Call->getCalledFunction();
                if (!F) {
                    return mkError("Indirect function calls not handled: ", &I);
                }
                assert(F->hasName());
                StringRef Name{F->getName()};

                // These are the calls we currently no-op/ignore
                if (Name == "__assert_fail" or
                    Name == "g_assertion_message_expr" or
                    isa<DbgValueInst>(I) or isa<DbgLabelInst>(I) or
                    isa<DbgDeclareInst>(I) or
                    (F->isIntrinsic() and
                     (F->getIntrinsicID() == Intrinsic::lifetime_start or
                      F->getIntrinsicID() == Intrinsic::lifetime_end))) {
                    break;
                }

                auto getArgs = [&]() {
                    SmallVector<TcgV, 4> Args;
                    for (uint32_t i = 0; i < Call->arg_size(); ++i) {
                        if (auto BB =
                                dyn_cast<BasicBlock>(Call->getArgOperand(i))) {
                            Args.push_back(Mapper.mapTcgLabel(BB));
                        } else {
                            Expected<TcgV> Mapped =
                                Mapper.mapAndEmit(Call->getArgOperand(i));
                            if (!Mapped) {
                                return SmallVector<TcgV, 4>{};
                            }
                            Args.push_back(Mapped.get());
                        }
                    }
                    return Args;
                };

                // Function names sometimes contain embedded type information to
                // handle polymorphic arguments, for instance
                //
                //   llvm.memcpy.p0i8.p0i8.i64
                //
                // specifying the source and desination pointer types as i8* and
                // the size argument as an i64.
                //
                // Find the index for the first '.' before the types are
                // specified
                //
                //   llvm.memcpy.p0i8.p0i8.i64
                //              ^- index of this '.'
                size_t IndexBeforeTypes = StringRef::npos;
                for (size_t i = Name.size() - 1; i > 0; --i) {
                    const char c = Name[i];
                    bool ValidType = (c >= '0' and c <= '9') or c == 'i' or
                                     c == 'p' or c == 'a' or c == 'v' or
                                     c == 'x';
                    if (c == '.') {
                        IndexBeforeTypes = i;
                    } else if (!ValidType) {
                        break;
                    }
                }
                const StringRef StrippedName = Name.substr(0, IndexBeforeTypes);

                PseudoInst PInst = getPseudoInstFromCall(Call);

                if (F->isIntrinsic()) {
                    auto Args = getArgs();
                    if (!translateIntrinsicCall(Tcg, Call, F, Args, Mapper)) {
                        return mkError("Unable to map intrinsic: ", Call);
                    }
                } else if (PInst != InvalidPseudoInst) {
                    if (!translatePseudoInstCall(C, Tcg, Call, PInst, Mapper,
                                                 TcgGlobals)) {
                        return mkError("Unable to map pseudo inst: ", Call);
                    }
                } else if (auto Args = getArgs();
                           StrippedName == "extract32" and
                           Args[2].Kind == IrImmediate) {
                    Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
                    if (!MaybeRes) {
                        return MaybeRes.takeError();
                    }
                    Tcg.genExtract(false, *MaybeRes, Args[0], Args[1], Args[2]);
                } else if (auto Args = getArgs();
                           StrippedName == "extract64" and
                           Args[2].Kind == IrImmediate) {
                    Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
                    if (!MaybeRes) {
                        return MaybeRes.takeError();
                    }
                    Tcg.genExtract(false, *MaybeRes, Args[0], Args[1], Args[2]);
                } else if (auto Args = getArgs();
                           StrippedName == "sextract32" and
                           Args[1].Kind == IrImmediate) {
                    Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
                    if (!MaybeRes) {
                        return MaybeRes.takeError();
                    }
                    Tcg.genExtract(true, *MaybeRes, Args[0], Args[1], Args[2]);
                } else if (StrippedName == "sextract64" and
                           Args[1].Kind == IrImmediate) {
                    Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
                    if (!MaybeRes) {
                        return MaybeRes.takeError();
                    }
                    Tcg.genExtract(true, *MaybeRes, Args[0],
                                   TcgV::makeImmediate("0", 32, 32), Args[1]);
                } else if (StrippedName == "deposit32") {
                    auto Args = getArgs();
                    Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
                    if (!MaybeRes) {
                        return MaybeRes.takeError();
                    }
                    Tcg.genDeposit(*MaybeRes, Args[0], Args[1], Args[2],
                                   Args[3]);
                } else if (StrippedName == "deposit64") {
                    auto Args = getArgs();
                    Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
                    if (!MaybeRes) {
                        return MaybeRes.takeError();
                    }
                    Tcg.genDeposit(*MaybeRes, Args[0], Args[1], Args[2],
                                   Args[3]);
                } else if (compat::isFunctionQemuHelper(Name)) {
                    auto Args = getArgs();
                    // Map and adapt arguments to the call
                    SmallVector<TcgV, 8> IArgs;
                    for (auto Arg : Args) {
                        IArgs.push_back(Tcg.materialize(Arg));
                    }
                    Tcg.genCallHelper(Name, IArgs.begin(), IArgs.end());
                } else {
                    auto Args = getArgs();
                    if (!AllowDeclCall and F->isDeclaration()) {
                        return mkError("call to declaration: ", Call);
                    }

                    if (!F->isDeclaration() and
                        HasTranslatedFunction.find(F) ==
                            HasTranslatedFunction.end()) {
                        return mkError(
                            "call to function which failed to translate: ",
                            Call);
                    }

                    StringRef Name = F->getName();
                    Name.consume_front("helper_");

                    Expected<TcgV> MaybeRet = mapCallReturnValue(Mapper, Call);

                    Annotations Ann{};
                    if (auto It = AnnotationMap.find(F);
                        It != AnnotationMap.end()) {
                        // TODO: This is an unnecessary copy, we currently
                        // use that a default constructed `Annotations` will
                        // return 0 for all argument flags without
                        // allocating any extra space.
                        Ann = It->second;
                    }

                    SmallVector<TcgV, 6> TcgArgs;
                    if (ForwardContext) {
                        TcgArgs.push_back(Tcg.getDisasContext());
                    }
                    if (!F->isDeclaration() and MaybeRet) {
                        TcgArgs.push_back(*MaybeRet);
                    }
                    for (size_t I = 0; I < Args.size(); ++I) {
                        if (Ann.isSet(I, ArgumentAnnotation::Immediate)) {
                            TcgArgs.push_back(Args[I]);
                        } else {
                            TcgArgs.push_back(Tcg.materialize(Args[I]));
                        }
                    }

                    if (!F->isDeclaration()) {
                        SmallString<64> Str;
                        Twine T = "emit_" + Name;
                        T.toVector(Str);
                        Tcg.genCallCFunc(Str, {}, TcgArgs.begin(),
                                         TcgArgs.end());
                    } else {
                        TcgV Ret = (MaybeRet) ? *MaybeRet : TcgV{};
                        Tcg.genCallCFunc(Name, Ret, TcgArgs.begin(),
                                         TcgArgs.end());
                    }
                }
            } break;
            case Instruction::ICmp: {
                auto *ICmp = cast<ICmpInst>(&I);
                Expected<TcgV> Op1 = Mapper.mapAndEmit(I.getOperand(0));
                if (!Op1) {
                    return mkError("Couldn't map first op: ", ICmp);
                }
                Expected<TcgV> Op2 = Mapper.mapAndEmit(I.getOperand(1));
                if (!Op2) {
                    return mkError("Couldn't map first op: ", ICmp);
                }

                ICmpInst::Predicate LlvmPred = ICmp->getPredicate();

                if (Op1.get().Kind == IrPtrToOffset) {
                    Expected<TcgV> Res = Mapper.mapCondAndEmit(
                        &I, Op1.get().TcgSize, Op1.get().LlvmSize);
                    if (!Res) {
                        return mkError("couldn't map icmp result", &I);
                    }
                    Tcg.genVecCmp(Res.get(), LlvmPred, Op1.get(), Op2.get());
                } else {
                    Expected<TcgV> Res =
                        Mapper.mapCondAndEmit(&I, Op1.get().TcgSize, 1);
                    if (!Res) {
                        return mkError("couldn't map icmp result", &I);
                    }
                    auto IOp1 = Tcg.materialize(Op1.get());
                    if (ICmp->isSigned()) {
                        ensureSignBitIsSet(Tcg, IOp1);
                        ensureSignBitIsSet(Tcg, Op2.get());
                    }
                    if (Op2.get().Kind == IrImmediate) {
                        Tcg.genSetcondI(LlvmPred, Res.get(), IOp1, Op2.get());
                    } else {
                        Tcg.genSetcond(LlvmPred, Res.get(), IOp1, Op2.get());
                    }
                }

            } break;
            case Instruction::Select: {
                auto Select = cast<SelectInst>(&I);
                Expected<TcgV> Res = Mapper.mapAndEmit(&I);
                if (!Res) {
                    return mkError("Couldn't map select result", &I);
                }
                if (Res.get().Kind == IrPtr) {
                    return mkError(
                        "Select statements for pointer types not supported: ",
                        Select);
                }
                Expected<TcgV> Cond = Mapper.mapAndEmit(Select->getCondition());
                if (!Cond) {
                    return mkError("Error mapping select cond");
                }
                Expected<TcgV> True = Mapper.mapAndEmit(Select->getTrueValue());
                if (!True) {
                    return mkError("Couldn't map True for select instruction: ",
                                   Select);
                }
                Expected<TcgV> False =
                    Mapper.mapAndEmit(Select->getFalseValue());
                if (!False) {
                    return mkError(
                        "Couldn't map False for select instruction: ", Select);
                }

                if (Res.get().Kind == IrPtrToOffset) {
                    Tcg.genVecBitsel(Res.get(), Cond.get(), True.get(),
                                     False.get());
                } else if (Cond.get().Kind == IrImmediate) {
                    assert(Res.get().Kind != IrImmediate);
                    const TcgV MTrue = Tcg.materialize(True.get());
                    const TcgV MFalse = Tcg.materialize(False.get());
                    Tcg.genMov(Res.get(), C.ternary(Cond.get(), MTrue, MFalse));
                } else {
                    const TcgV Zero =
                        TcgV::makeImmediate("0", Res.get().TcgSize, 1);
                    TcgSizeAdapter ACond(Tcg, Cond.get());
                    TcgSizeAdapter ATrue(Tcg, True.get());
                    TcgSizeAdapter AFalse(Tcg, False.get());
                    if (True.get().Kind == IrImmediate or
                        False.get().Kind == IrImmediate) {
                        auto CTrue =
                            Tcg.materialize(ATrue.get(Res.get().TcgSize));
                        auto CFalse =
                            Tcg.materialize(AFalse.get(Res.get().TcgSize));

                        auto CCond = ACond.get(CTrue.TcgSize);

                        Tcg.genMovcond(CmpInst::Predicate::ICMP_NE, Res.get(),
                                       CCond, Zero, CTrue, CFalse);
                    } else {
                        Tcg.genMovcond(CmpInst::Predicate::ICMP_NE, Res.get(),
                                       ACond.get(Res.get().TcgSize), Zero,
                                       ATrue.get(Res.get().TcgSize),
                                       AFalse.get(Res.get().TcgSize));
                    }
                }
            } break;
            case Instruction::Ret: {
                auto Ret = cast<ReturnInst>(&I);
                if (Ret->getNumOperands() == 0)
                    break;

                assert(TAD.hasReturnValue());
                Expected<TcgV> T = Mapper.mapAndEmit(Ret->getReturnValue());
                if (!T) {
                    return T.takeError();
                }
                if (T.get().Kind == IrImmediate) {
                    Tcg.genMovI(TAD.ReturnValue, T.get());
                } else if ((TAD.flags & SkipReturnMov) == 0) {
                    Tcg.genMov(TAD.ReturnValue, T.get());
                }
            } break;
            case Instruction::Load: {
                auto *Load = cast<LoadInst>(&I);
                auto *LlvmPtr = Load->getPointerOperand();

                Expected<TcgV> Mapped = Mapper.mapAndEmit(LlvmPtr);
                if (!Mapped) {
                    return Mapped.takeError();
                }
                switch (Mapped.get().Kind) {
                case IrPtr: {
                    Expected<TcgV> Res = Mapper.mapAndEmit(Load);
                    if (!Res) {
                        return Res.takeError();
                    }
                    Tcg.genHostLoad(Res.get(), Mapped.get(), 0);
                } break;
                case IrImmediate: {
                    Expected<TcgV> Res = Mapper.mapAndEmit(Load);
                    if (!Res) {
                        return Res.takeError();
                    }
                    // Add pointer dereference to immediate address
                    Tcg.genMovI(Res.get(),
                                C.deref(Mapped.get(), Res.get().LlvmSize,
                                        Res.get().TcgSize));
                } break;
                case IrValue: {
                    Expected<TcgV> Res = Mapper.mapAndEmit(Load);
                    if (!Res) {
                        return Res.takeError();
                    }
                    Tcg.genMov(Res.get(), Mapped.get());
                } break;
                case IrPtrToOffset: {
                    Expected<TcgV> Res = Mapper.mapAndEmit(Load);
                    if (!Res) {
                        return Res.takeError();
                    }
                    Tcg.genHostLoadFromVec(Res.get(), Mapped.get());
                } break;
                default:
                    return mkError("Load from unsupported TcgV type");
                };

            } break;
            case Instruction::Store: {
                auto *Store = cast<StoreInst>(&I);
                Expected<TcgV> Val =
                    Mapper.mapAndEmit(Store->getValueOperand());
                if (!Val) {
                    return Val.takeError();
                }
                auto *LlvmPtr = Store->getPointerOperand();
                Expected<TcgV> Mapped = Mapper.mapAndEmit(LlvmPtr);
                if (!Mapped) {
                    return Mapped.takeError();
                }
                if (Mapped.get().Kind == IrValue) {
                    switch (Val.get().Kind) {
                    case IrImmediate: {
                        Tcg.genMovI(Mapped.get(), Val.get());
                    } break;
                    case IrValue: {
                        Tcg.genMov(Mapped.get(), Val.get());
                    } break;
                    default:
                        return mkError("Store from unsupported TcgV type");
                    };
                } else if (Mapped.get().Kind == IrPtr) {
                    Tcg.genHostStore(Mapped.get(), Tcg.materialize(Val.get()),
                                     0);
                } else if (Mapped.get().Kind == IrPtrToOffset) {
                    // Stores to IrPtrToOffset are ignored, they are an artifact
                    // of IrPtrToOffset arguments being pointers. Stores to
                    // results are instead taken care of by whatever instruction
                    // generated the result.
                } else {
                    return mkError("Store to unsupported TcgV kind: ", Store);
                }
            } break;
            case Instruction::Unreachable: {
                // TODO:
                // Out << "/* unreachable */\n";
            } break;
            case Instruction::Switch: {
                auto Switch = cast<SwitchInst>(&I);
                // Operands to switch instructions alternate between
                // case values and the corresponding label:
                //   Operands: { Cond, DefaultLabel, Case0, Label0, Case1,
                //   Label1, ... }
                Expected<TcgV> Val = Mapper.mapAndEmit(Switch->getOperand(0));
                if (!Val) {
                    return Val.takeError();
                }
                const TcgV Default =
                    Mapper.mapTcgLabel(cast<BasicBlock>(Switch->getOperand(1)));
                for (uint32_t i = 2; i < Switch->getNumOperands(); i += 2) {
                    Expected<TcgV> BranchVal =
                        Mapper.mapAndEmit(Switch->getOperand(i));
                    if (!BranchVal) {
                        return BranchVal.takeError();
                    }
                    const TcgV Branch = Mapper.mapTcgLabel(
                        cast<BasicBlock>(Switch->getOperand(i + 1)));
                    Tcg.genBrcond(CmpInst::Predicate::ICMP_EQ, Val.get(),
                                  BranchVal.get(), Branch);
                }
                Tcg.genBr(Default);
            } break;
            case Instruction::Freeze: {
            } break;
            default: {
                return mkError("Instruction not yet implemented", &I);
            }
            }
        }
    }

    return Error::success();
}
