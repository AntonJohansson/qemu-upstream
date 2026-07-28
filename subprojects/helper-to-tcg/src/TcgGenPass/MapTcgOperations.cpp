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

#include "ValueMapping.hpp"

#include "CmdLineOptions.hpp"
#include "Error.hpp"
#include "FunctionAnnotation.hpp"
#include "LlvmCompat.hpp"
#include "PseudoInst.hpp"
#include "TcgEmit.hpp"
#include "TcgType.hpp"
#include "ValueMapping.hpp"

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

//
// Map TCG Operations
//
// Forward pass over the IR, emitting expressions to TCG using the provided
// `TempAllocationData` value mapping.
//

using namespace llvm;

// Wrapper class around a TcgV to cast it to/from 32-/64-bit
class TcgSizeAdapter {
    TcgEmitter &TE;
    const TcgV Orig;
    TcgV Adapted;

  public:
    TcgSizeAdapter(TcgEmitter &TE, const TcgV Orig) : TE(TE), Orig(Orig) {}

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
        TE.defineNewTemp(Adapted);
        if (Size == 32) {
            TE.genExtrlI64I32(Adapted, Orig);
        } else {
            TE.genExtuI32I64(Adapted, Orig);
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
    TcgEmitter &TE;
    const TempAllocationData &TAD;

    llvm::DenseMap<const BasicBlock *, LabelInfo> Labels;
    // Keep track of whether a TcgV has been defined already, or not
    SmallBitVector HasBeenDefined;

  public:
    Mapper(TcgEmitter &TE, const TempAllocationData &TAD) : TE(TE), TAD(TAD) {
        // Default to size of previously mapped TcgVs
        HasBeenDefined.resize(TAD.Map.size());
    }

    bool hasBeenDefined(const TcgV &V) { return HasBeenDefined[V.Id]; }

    void define(const TcgV &V) { HasBeenDefined.set(V.Id); }

    LabelInfo mapBbAndEmit(BasicBlock *BB, LabelKind Kind = LabelKind::Tcg) {
        auto It = Labels.find(BB);
        if (It == Labels.end()) {
            TcgV Label = TcgV::makeLabel();
            if (Kind == LabelKind::Tcg) {
                TE.defineNewTemp(Label);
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

    const TcgV defineValue(const Value *V, bool ForceNondef = false) {
        // `Value` should have already been mapped by previous passes.
        auto It = TAD.Map.find(V);
        assert(It != TAD.Map.end());
        const TcgV Tcg = It->second;

        // Using that `TcgV` ids are sequential for a function and start
        // from 0.
        // TODO: Might be nice to just track a maximum from previous passes.
        if (Tcg.Id >= HasBeenDefined.size()) {
            HasBeenDefined.resize(Tcg.Id + 1);
        }
        if (!HasBeenDefined[Tcg.Id]) {
            if (!isa<Argument>(V) and
                (!TAD.hasReturnValue() or Tcg != TAD.ReturnValue) and
                !Tcg.ConstantExpression and Tcg.Kind != IrImmediate) {
                if (!ForceNondef) {
                    HasBeenDefined.set(Tcg.Id);
                    TE.defineNewTemp(Tcg);
                }
            }
        }

        return Tcg;
    }
};

static void ensureSignBitIsSet(TcgEmitter &TE, const TcgV &T) {
    if (T.LlvmSize == T.TcgSize or T.Kind != IrValue) {
        return;
    }
    TE.genExtract(true, T, T, TcgV::makeImmediate("0", T.TcgSize, T.LlvmSize),
                  TcgV::makeImmediate(Twine((int)T.LlvmSize).str(), T.TcgSize,
                                      T.LlvmSize));
}

static const TcgV mapCallReturnValue(Mapper &Mapper, CallInst *Call,
                                     bool CallToDecl = false) {
    // Only map return value if it has > 0 uses.  Destination values of call
    // instructions are the only ones which LLVM will not remove if unused.
    if (Call->getType()->isVoidTy() or Call->getNumUses() == 0) {
        return {};
    }
    return Mapper.defineValue(Call, CallToDecl);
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

static bool translatePseudoInstCall(CEmitter &CE, TcgEmitter &TE,
                                    CallInst *Call, PseudoInst PInst,
                                    Mapper &Mapper,
                                    const TcgGlobalMap &TcgGlobals,
                                    const TcgV Ret, ArrayRef<const TcgV> Args) {
    switch (PInst) {
    case IdentityMap: {
        // Nothing to do
    } break;
    case GetPC: {
        const TcgV Res = mapCallReturnValue(Mapper, Call);
        SmallVector<TcgV, 1> IArgs;
        IArgs.push_back(Res);
        TE.genCallHelper("helper_getpc", IArgs.begin(), IArgs.end());
    } break;
    case PtrAdd: {
        assert(Args[0].Kind == IrPtr or Args[0].Kind == IrPtrToOffset);
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        if (Args[0].Kind == IrPtr) {
            TE.genAddPtr(*MaybeRes, Args[0], Args[1]);
        } else {
            assert(Args[1].Kind == IrValue);
            TE.genValueToPtr(*MaybeRes, Args[1]);
            TE.genAddPtr(*MaybeRes, *MaybeRes, Args[0]);
            TE.genAddPtr(*MaybeRes, *MaybeRes, TE.getGlobalEnv());
        }
    } break;
    case Brcond: {
        auto LlvmPred = static_cast<ICmpInst::Predicate>(
            cast<ConstantInt>(Call->getOperand(0))->getZExtValue());
        TE.genBrcond(LlvmPred, Args[1], Args[2], Args[3]);
        if (!Call->hasMetadata("fallthrough")) {
            TE.genBr(Args[4]);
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
            ensureSignBitIsSet(TE, Args[1]);
            ensureSignBitIsSet(TE, Args[2]);
        }
        TE.genMovcond(LlvmPred, *MaybeRes, Args[1], Args[2], Args[3], Args[4]);
    } break;
    case VecSplat: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        TE.genVecSplat(*MaybeRes, Args[0]);
    } break;
    case VecConstant: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        TE.genVecArrSplat(*MaybeRes, Args[0]);
    } break;
    case VecNot: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        TE.genVecNot(*MaybeRes, Args[0]);
    } break;
    case VecNotStore: {
        TE.genVecNot(Args[0], Args[1]);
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
        TE.genVecBinOp(Opcode, *MaybeRes, Args[0], Args[1]);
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
        TE.genVecBinOp(Opcode, Args[0], Args[1], Args[2]);
    } break;
    case VecSignedSatAddStore: {
        TE.genVecSignedSatAdd(Args[0], Args[1], Args[2]);
    } break;
    case VecSignedSatSubStore: {
        TE.genVecSignedSatSub(Args[0], Args[1], Args[2]);
    } break;
    case VecSelectStore: {
        TE.genVecBitsel(Args[0], Args[1], Args[2], Args[3]);
    } break;
    case VecAbsStore: {
        TE.genAbs(Args[0], Args[1]);
    } break;
    case VecSignedMaxStore: {
        TE.genVecSignedMax(Args[0], Args[1], Args[2]);
    } break;
    case VecUnsignedMaxStore: {
        TE.genVecUnsignedMax(Args[0], Args[1], Args[2]);
    } break;
    case VecSignedMinStore: {
        TE.genVecSignedMin(Args[0], Args[1], Args[2]);
    } break;
    case VecUnsignedMinStore: {
        TE.genVecUnsignedMin(Args[0], Args[1], Args[2]);
    } break;
    case VecTruncStore: {
        uint8_t DstElementBits =
            cast<ConstantInt>(Call->getOperand(0))->getZExtValue();
        TE.genVecTrunc(DstElementBits, Args[1], Args[2]);
    } break;
    case VecCompare: {
        const TcgV Res = mapCallReturnValue(Mapper, Call);
        auto LlvmPred = static_cast<ICmpInst::Predicate>(
            cast<ConstantInt>(Call->getOperand(0))->getZExtValue());
        TE.genVecCmp(Res, LlvmPred, Args[1], Args[2]);
    } break;
    case VecWideCondBitsel: {
        const TcgV Res = mapCallReturnValue(Mapper, Call);
        TE.genVecBitsel(Res, Args[0], Args[1], Args[2]);
        break;
    } break;
    case VecWideCondBitselStore: {
        TE.genVecBitsel(Args[0], Args[1], Args[2], Args[3]);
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
        TE.genGuestLoad(*MaybeRes, TE.materialize(Args[0]),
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
        TE.genGuestStore(Args[0], Args[1], MemOpStream.str().c_str());
    } break;
    case Exception: {
        // Map and adapt arguments to the call
        SmallVector<TcgV, 8> IArgs;
        for (auto Arg : Args) {
            IArgs.push_back(TE.materialize(Arg));
        }
        TE.genCallHelper("helper_raise_exception", IArgs.begin(), IArgs.end());
    } break;
    default:
        // unmapped pseudo inst
        return false;
    }
    return true;
}

static bool translateIntrinsicCall(TcgEmitter &TE, CallInst *Call, Function *F,
                                   const SmallVector<TcgV, 4> &Args,
                                   Mapper &Mapper) {
    switch (F->getIntrinsicID()) {
    case Intrinsic::abs: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        TE.genAbs(*MaybeRes, Args[0]);
    } break;
    case Intrinsic::smax: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        TE.genVecSignedMax(*MaybeRes, Args[0], Args[1]);
    } break;
    case Intrinsic::smin: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        TE.genVecSignedMin(*MaybeRes, Args[0], Args[1]);
    } break;
    case Intrinsic::umax: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        TE.genVecUnsignedMax(*MaybeRes, Args[0], Args[1]);
    } break;
    case Intrinsic::umin: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        TE.genVecUnsignedMin(*MaybeRes, Args[0], Args[1]);
    } break;
    case Intrinsic::sadd_sat: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        TE.genVecSignedSatAdd(*MaybeRes, Args[0], Args[1]);
    } break;
    case Intrinsic::ssub_sat: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        TE.genVecSignedSatSub(*MaybeRes, Args[0], Args[1]);
    } break;
    case Intrinsic::usub_sat: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        if (Args[0].Kind == IrPtrToOffset) {
            TE.genVecUnsignedSatSub(*MaybeRes, Args[0], Args[1]);
        } else {
            TE.genUnsignedSatSub(*MaybeRes, Args[0], Args[1]);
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
        TE.genCountLeadingZeros(*MaybeRes, Args[0]);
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
        TE.genCountTrailingZeros(*MaybeRes, Args[0]);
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
        TE.genCountOnes(*MaybeRes, Args[0]);
    } break;
    case Intrinsic::bswap: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        TE.genByteswap(*MaybeRes, Args[0]);
    } break;
    case Intrinsic::fshl: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        TE.genFunnelShl(*MaybeRes, Args[0], Args[1], Args[2]);
    } break;
    case Intrinsic::bitreverse: {
        Expected<TcgV> MaybeRes = mapCallReturnValue(Mapper, Call);
        if (!MaybeRes) {
            return false;
        }
        TE.genBitreverse(*MaybeRes, Args[0]);
    } break;
    case Intrinsic::memcpy: {
        TE.genVecMemcpy(Args[0], Args[1], Args[2]);
    } break;
    case Intrinsic::memset: {
        TE.genVecMemset(Args[0], Args[1], Args[2]);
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
                       const SmallPtrSet<Function *, 16> HasTranslatedFunction,
                       const TempAllocationData &TAD, TcgEmitter &TE,
                       CEmitter &CE) {
    Mapper Mapper(TE, TcgGlobals, *F->getParent(), TAD);
    for (auto *BB : Blocks) {
        // Set label if not first basic block
        if (BB != &F->getEntryBlock()) {
            const TcgV Label = Mapper.mapTcgLabel(BB);
            TE.genSetLabel(Label);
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
                Mapper.defineValue(Alloca);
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
                    const TcgV Condition =
                        Mapper.defineValue(Branch->getCondition());
                    const TcgV CCondition = TE.materialize(Condition);
                    const TcgV True =
                        Mapper.mapTcgLabel(Branch->getSuccessor(0));
                    const TcgV False =
                        Mapper.mapTcgLabel(Branch->getSuccessor(1));

                    // Jump if condition is != 0
                    auto Zero = TcgV::makeImmediate("0", CCondition.TcgSize, 1);
                    TE.genBrcond(CmpInst::Predicate::ICMP_NE, CCondition, Zero,
                                 True);
                    TE.genBr(False);
                } else {
                    const TcgV Label =
                        Mapper.mapTcgLabel(Branch->getSuccessor(0));
                    TE.genBr(Label);
                }
            } break;
            case Instruction::SExt: {
                auto SExt = cast<SExtInst>(&I);

                const TcgV Src = Mapper.defineValue(SExt->getOperand(0));
                if (Src.Kind == IrPtrToOffset) {
                    const TcgV Res = Mapper.defineValue(&I);
                    TE.genVecSext(Res.LlvmSize, Res, Src);
                } else {
                    const TcgV Res = Mapper.defineValue(&I);
                    if (Res.LlvmSize < 32) {
                        return mkError("sext to unsupported size: ", &I);
                    }
                    if (Src.Kind == IrPtrToOffset) {
                        return mkError("sext on vector type not supported: ",
                                       &I);
                    }
                    if (Src.LlvmSize > 1 and Src.LlvmSize < 32) {
                        // TODO: Here we are using the fact that we
                        // support (16,64), (8,64). Also, move to TcgEmit
                        auto FuncStr =
                            Twine("tcg_gen_ext")
                                .concat(std::to_string(Src.LlvmSize))
                                .concat("s_i")
                                .concat(std::to_string(Res.TcgSize))
                                .str();
                        auto ASrc = TcgSizeAdapter(TE, Src);
                        TE.emitCallTcg(FuncStr,
                                       {Res, ASrc.get(Res.TcgSize)});
                    } else if (Src.LlvmSize == 1 and Res.TcgSize == 32) {
                        TE.genMov(Res, Src);
                    } else {
                        TE.genExtI32I64(Res, Src);
                    }
                }
            } break;
            case Instruction::ZExt: {
                auto ZExt = cast<ZExtInst>(&I);

                const TcgV Src = Mapper.defineValue(ZExt->getOperand(0));
                auto *DestTy = ZExt->getDestTy();
                if (DestTy->isIntegerTy()) {
                    const uint32_t ResLlvmSize =
                        cast<IntegerType>(DestTy)->getIntegerBitWidth();
                    const uint32_t ResTcgSize = llvmToTcgSize(ResLlvmSize);
                    if (ResLlvmSize > 64) {
                        return mkError("Invalid size: ", &I);
                    }
                    const uint32_t SrcLlvmSize = Src.LlvmSize;
                    const uint32_t SrcTcgSize = Src.TcgSize;

                    const TcgV Res = Mapper.defineValue(&I);
                    if (SrcTcgSize == ResTcgSize) {
                        TE.genMov(Res, Src);
                    } else if (SrcTcgSize > Res.TcgSize and SrcLlvmSize == 1) {
                        // Paradoxically we may need to emit an extract
                        // instruction for when a zero extension is requested.
                        // This is to account for the fact that "booleans" in
                        // tcg can be both 64- and 32-bit. So for instance zext
                        // i1 -> i32, here i1 may actually be 64-bit.
                        TE.genExtrlI64I32(Res, Src);
                    } else {
                        TE.genExtuI32I64(Res, Src);
                    }
                } else if (DestTy->isVectorTy()) {
                    const TcgV Res = Mapper.defineValue(&I);
                    TE.genVecZext(Res.LlvmSize, Res, Src);
                } else {
                    return mkError("Invalid TcgSize!");
                }
            } break;
            case Instruction::Trunc: {
                auto Trunc = cast<TruncInst>(&I);

                const TcgV Src = Mapper.defineValue(Trunc->getOperand(0));
                const TcgV Res = Mapper.defineValue(&I);
                if (Res.Kind == IrValue) {
                    if (Src.TcgSize == 64) {
                        if (Res.LlvmSize == 32) {
                            // 64 -> 32
                            TE.genExtrlI64I32(Res, Src);
                        } else {
                            // 64 -> 16,8,1
                            auto Offset = TcgV::makeImmediate("0", Res.TcgSize,
                                                              Res.LlvmSize);
                            // TODO: ??
                            auto Size = TcgV::makeImmediate(
                                Twine((int)Res.LlvmSize).str(), Res.TcgSize,
                                Res.LlvmSize);
                            auto Temp = TcgV::makeTemp(64, 64, IrValue);
                            TE.defineNewTemp(Temp);
                            TE.genExtract(false, Temp, Src, Offset, Size);
                            TE.genExtrlI64I32(Res, Temp);
                        }
                    } else if (Src.TcgSize == 32) {
                        // 32 -> 16,8,1
                        // 16 -> 8,1
                        //  8 -> 1
                        auto Offset =
                            TcgV::makeImmediate("0", Res.TcgSize, Res.LlvmSize);
                        auto Size =
                            TcgV::makeImmediate(Twine((int)Res.LlvmSize).str(),
                                                Res.TcgSize, Res.LlvmSize);
                        TE.genExtract(false, Res, Src, Offset, Size);
                    } else {
                        return mkError("Invalid TcgSize!");
                    }
                } else if (Res.Kind == IrPtrToOffset) {
                    TE.genVecTrunc(Res.LlvmSize, Res, Src);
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
                TcgV Op1 = Mapper.defineValue(Bin->getOperand(0));
                TcgV Op2 = Mapper.defineValue(Bin->getOperand(1));
                const TcgV Res = Mapper.defineValue(Bin);

                // Swap operands if the first op. is an immediate
                // and the operator is commutative
                if (Op1.Kind == IrImmediate and Op2.Kind != IrImmediate and
                    Bin->isCommutative()) {
                    std::swap(Op1, Op2);
                }

                if (Res.Kind == IrValue) {
                    // Adapt sizes to account for boolean values where
                    // `LlvmSize` is 1, and `TcgSize` is either 32 or 64.
                    //
                    // Also materialize both arguments to skip trivial
                    // sanity checks found in `tcg_gen_[op]i*()` since e.g.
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
                    // is feasible with some help from `canoncializeIR()`.
                    TcgSizeAdapter AOp1(TE, TE.materialize(Op1));
                    TcgSizeAdapter AOp2(TE, TE.materialize(Op2));

                    TE.genBinOp(Res, Bin->getOpcode(), AOp1.get(Res.TcgSize),
                                AOp2.get(Res.TcgSize));
                } else if (Res.Kind == IrPtrToOffset) {
                    TE.genVecBinOp(Bin->getOpcode(), Res, Op1, Op2);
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
                            const TcgV Op =
                                Mapper.defineValue(Call->getArgOperand(i));
                            Args.push_back(Op);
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

                if (F->isIntrinsic()) {
                    auto Args = getArgs();
                    if (!translateIntrinsicCall(Tcg, Call, F, Args, Mapper)) {
                        return mkError("Unable to map intrinsic: ", Call);
                    }
                } else if (PseudoInst PInst = getPseudoInstFromCall(Call);
                           PInst != InvalidPseudoInst) {
                    auto Args = getArgs();
                    const TcgV Ret = mapCallReturnValue(Mapper, Call);
                    if (!translatePseudoInstCall(C, Tcg, Call, PInst, Mapper,
                                                 TcgGlobals, Ret, Args)) {
                        return mkError("Unable to map pseudo inst: ", Call);
                    }
                } else if (auto Args = getArgs();
                           StrippedName == "extract32" and
                           Args[2].Kind == IrImmediate) {
                    const TcgV Ret = mapCallReturnValue(Mapper, Call);
                    TE.genExtract(false, Ret, Args[0], Args[1], Args[2]);
                } else if (auto Args = getArgs();
                           StrippedName == "extract64" and
                           Args[2].Kind == IrImmediate) {
                    const TcgV Ret = mapCallReturnValue(Mapper, Call);
                    TE.genExtract(false, Ret, Args[0], Args[1], Args[2]);
                } else if (auto Args = getArgs();
                           StrippedName == "sextract32" and
                           Args[1].Kind == IrImmediate) {
                    const TcgV Ret = mapCallReturnValue(Mapper, Call);
                    TE.genExtract(true, Ret, Args[0], Args[1], Args[2]);
                } else if (StrippedName == "sextract64" and
                           Args[1].Kind == IrImmediate) {
                    const TcgV Ret = mapCallReturnValue(Mapper, Call);
                    TE.genExtract(true, Ret, Args[0],
                                  TcgV::makeImmediate("0", 32, 32), Args[1]);
                } else if (StrippedName == "deposit32") {
                    auto Args = getArgs();
                    const TcgV Ret = mapCallReturnValue(Mapper, Call);
                    TE.genDeposit(Ret, Args[0], Args[1], Args[2], Args[3]);
                } else if (StrippedName == "deposit64") {
                    auto Args = getArgs();
                    const TcgV Ret = mapCallReturnValue(Mapper, Call);
                    TE.genDeposit(Ret, Args[0], Args[1], Args[2], Args[3]);
                } else if (compat::isFunctionQemuHelper(Name)) {
                    auto Args = getArgs();
                    // Map and adapt arguments to the call
                    SmallVector<TcgV, 8> IArgs;
                    for (auto Arg : Args) {
                        IArgs.push_back(TE.materialize(Arg));
                    }
                    TE.genCallHelper(Name, IArgs.begin(), IArgs.end());
                } else {
                    auto Args = getArgs();
                    const TcgV Ret = mapCallReturnValue(Mapper, Call);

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
                        TcgArgs.push_back(TE.getDisasContext());
                    }
                    if (!F->isDeclaration() and Ret.Kind != IrInvalid) {
                        TcgArgs.push_back(Ret);
                    }
                    for (size_t I = 0; I < Args.size(); ++I) {
                        if (Ann.isSet(I, ArgumentAnnotation::Immediate)) {
                            TcgArgs.push_back(Args[I]);
                        } else {
                            TcgArgs.push_back(TE.materialize(Args[I]));
                        }
                    }

                    if (!F->isDeclaration()) {
                        // TODO:
                        SmallString<64> Str;
                        Twine T = "emit_" + Name;
                        T.toVector(Str);
                        TE.genCallCFunc(Str, {}, TcgArgs.begin(),
                                        TcgArgs.end());
                    } else {
                        TE.genCallCFunc(Name, Ret, TcgArgs.begin(),
                                        TcgArgs.end());
                    }
                }
            } break;
            case Instruction::ICmp: {
                auto *ICmp = cast<ICmpInst>(&I);
                const TcgV Op1 = Mapper.defineValue(I.getOperand(0));
                const TcgV Op2 = Mapper.defineValue(I.getOperand(1));
                const TcgV Res = Mapper.defineValue(ICmp);

                ICmpInst::Predicate LlvmPred = ICmp->getPredicate();

                if (Op1..Kind == IrPtrToOffset) {
                    TE.genVecCmp(Res, LlvmPred, Op1, Op2);
                } else {
                    auto IOp1 = TE.materialize(Op1);
                    if (ICmp->isSigned()) {
                        ensureSignBitIsSet(TE, IOp1);
                        ensureSignBitIsSet(TE, Op2);
                    }
                    if (Op2.Kind == IrImmediate) {
                        TE.genSetcondI(LlvmPred, Res, IOp1, Op2);
                    } else {
                        TE.genSetcond(LlvmPred, Res, IOp1, Op2);
                    }
                }
            } break;
            case Instruction::Select: {
                auto Select = cast<SelectInst>(&I);
                const TcgV Res = Mapper.defineValue(Select);

                if (Res.Kind == IrPtr) {
                    return mkError(
                        "Select statements for pointer types not supported: ",
                        Select);
                }
                const TcgV Cond = Mapper.defineValue(Select->getCondition());
                const TcgV True = Mapper.defineValue(Select->getTrueValue());
                const TcgV False = Mapper.defineValue(Select->getFalseValue());

                if (Res.Kind == IrPtrToOffset) {
                    TE.genVecBitsel(Res, Cond, True, False);
                } else if (Cond.Kind == IrImmediate) {
                    assert(Res.Kind != IrImmediate);
                    const TcgV MTrue = TE.materialize(True);
                    const TcgV MFalse = TE.materialize(False);
                    TE.genMov(Res, CE.ternary(Cond, MTrue, MFalse));
                } else {
                    const TcgV Zero = TcgV::makeImmediate("0", Res.TcgSize, 1);
                    TcgSizeAdapter ACond(TE, Cond);
                    TcgSizeAdapter ATrue(TE, True);
                    TcgSizeAdapter AFalse(TE, False);
                    if (True.Kind == IrImmediate or False.Kind == IrImmediate) {
                        auto CTrue = TE.materialize(ATrue.get(Res.TcgSize));
                        auto CFalse = TE.materialize(AFalse.get(Res.TcgSize));
                        auto CCond = ACond.get(CTrue.TcgSize);

                        TE.genMovcond(CmpInst::Predicate::ICMP_NE, Res, CCond,
                                      Zero, CTrue, CFalse);
                    } else {
                        TE.genMovcond(CmpInst::Predicate::ICMP_NE, Res,
                                      ACond.get(Res.TcgSize), Zero,
                                      ATrue.get(Res.TcgSize),
                                      AFalse.get(Res.TcgSize));
                    }
                }
            } break;
            case Instruction::Ret: {
                auto Ret = cast<ReturnInst>(&I);
                if (Ret->getNumOperands() == 0) {
                    break;
                }
                assert(TAD.hasReturnValue());
                const TcgV Tcg = TAD.Map[Ret->getReturnValue()];
                if (Tcg.Kind == IrImmediate) {
                    TE.genMovI(TAD.ReturnValue, Tcg);
                } else if ((TAD.flags & SkipReturnMov) == 0) {
                    TE.genMov(TAD.ReturnValue, Tcg);
                }
            } break;
            case Instruction::Load: {
                auto *Load = cast<LoadInst>(&I);
                auto *LlvmPtr = Load->getPointerOperand();
                const TcgV Ptr = Mapper.defineValue(LlvmPtr);
                const TcgV Res = Mapper.defineValue(Load);

                switch (Ptr.Kind) {
                case IrPtr: {
                    TE.genHostLoad(Res, Ptr, 0);
                } break;
                case IrImmediate: {
                    // Add pointer dereference to immediate address
                    TE.genMovI(Res, CE.deref(Ptr, Res.LlvmSize, Res.TcgSize));
                } break;
                case IrValue: {
                    TE.genMov(Res, Ptr);
                } break;
                case IrPtrToOffset: {
                    TE.genHostLoadFromVec(Res, Ptr);
                } break;
                default:
                    return mkError("Load from unsupported TcgV type");
                };
            } break;
            case Instruction::Store: {
                auto *Store = cast<StoreInst>(&I);
                auto *LlvmPtr = Store->getPointerOperand();
                const TcgV Val = Mapper.defineValue(Store->getValueOperand());
                const TcgV Ptr = Mapper.defineValue(LlvmPtr);
                if (Ptr.Kind == IrValue) {
                    // TODO: Is this path still needed?
                    switch (Val.Kind) {
                    case IrImmediate: {
                        TE.genMovI(Ptr, Val);
                    } break;
                    case IrValue: {
                        TE.genMov(Ptr, Val);
                    } break;
                    default:
                        return mkError("Store from unsupported TcgV type");
                    };
                } else if (Ptr.Kind == IrPtr) {
                    TE.genHostStore(Ptr, TE.materialize(Val), 0);
                } else if (Mapped.Kind == IrPtrToOffset) {
                    // Stores to IrPtrToOffset are ignored, they are an artifact
                    // of IrPtrToOffset arguments being pointers. Stores to
                    // results are instead taken care of by whatever instruction
                    // generated the result.
                    // TODO: This is no longer true, double check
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
                const TcgV Val = Mapper.defineValue(Switch->getOperand(0));
                const TcgV Default =
                    Mapper.mapTcgLabel(cast<BasicBlock>(Switch->getOperand(1)));
                for (uint32_t i = 2; i < Switch->getNumOperands(); i += 2) {
                    const TcgV BranchVal =
                        Mapper.defineValue(Switch->getOperand(i));
                    const TcgV Branch = Mapper.mapTcgLabel(
                        cast<BasicBlock>(Switch->getOperand(i + 1)));
                    TE.genBrcond(CmpInst::Predicate::ICMP_EQ, Val, BranchVal,
                                 Branch);
                }
                TE.genBr(Default);
            } break;
            default: {
                return mkError("Instruction not yet implemented: ", &I);
            }
            }
        }
    }

    return Error::success();
}
