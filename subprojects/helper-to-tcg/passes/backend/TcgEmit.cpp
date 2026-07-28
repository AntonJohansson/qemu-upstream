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

#include "TcgEmit.h"
#include "CmdLineOptions.h"
#include "VectorLayout.hpp"
#include "backend/TcgType.h"

#include <algorithm> // For std::max

using namespace llvm;

// Function returning a TcgV representing the current MMU index.
// Needed for memory operations.
static const TcgV mmuindex() {
    if (ForwardContext) {
        return TcgV::makeImmediate("ctx->mem_idx", 32, 32);
    } else {
        return TcgV::makeImmediate(
            MmuIndexFunction + "(tcg_ctx->gen_tb->flags)", 32, 32);
    }
}

//
// TcgEmitter private functions
//

void TcgEmitter::genVecUnaryCall(StringRef Name, int ElementSize,
                                 const TcgV &Dst, const TcgV &Src,
                                 const TcgV &Size) {
    Out << Name << "(MO_" << ElementSize << ", " << getName(Dst) << ", "
        << getName(Src) << ", " << getName(Size) << ", " << getName(Size)
        << ");\n";

    // Track number of vector operations
    ++NumVectorInstructions;
}

void TcgEmitter::genVecBinaryCall(StringRef Name, int ElementSize,
                                  const TcgV &Dst, const TcgV &Src0,
                                  const TcgV &Src1, size_t Size) {
    Out << Name << "(MO_" << ElementSize << ", " << getName(Dst) << ", "
        << getName(Src0) << ", " << getName(Src1) << Size << ", " << Size
        << ");\n";
}

const std::string TcgEmitter::getType(const TcgV &Value) {
    switch (Value.Kind) {
    case IrValue:
        return Twine("TCGv_i").concat(Twine(Value.TcgSize)).str();
    case IrImmediate:
        if (Value.LlvmSize == 1) {
            return "bool";
        } else {
            return C.intType(false, Value.LlvmSize);
        }
    case IrPtr:
        return "TCGv_ptr";
    case IrPtrToOffset:
        return "intptr_t";
    case IrLabel:
        return "TCGLabel *";
    default:
        abort();
    }
}

inline StringRef mapPredicate(const CmpInst::Predicate &Pred) {
    switch (Pred) {
    case CmpInst::ICMP_EQ:
        return "TCG_COND_EQ";
    case CmpInst::ICMP_NE:
        return "TCG_COND_NE";
    case CmpInst::ICMP_UGT:
        return "TCG_COND_GTU";
    case CmpInst::ICMP_UGE:
        return "TCG_COND_GEU";
    case CmpInst::ICMP_ULT:
        return "TCG_COND_LTU";
    case CmpInst::ICMP_ULE:
        return "TCG_COND_LEU";
    case CmpInst::ICMP_SGT:
        return "TCG_COND_GT";
    case CmpInst::ICMP_SGE:
        return "TCG_COND_GE";
    case CmpInst::ICMP_SLT:
        return "TCG_COND_LT";
    case CmpInst::ICMP_SLE:
        return "TCG_COND_LE";
    default:
        abort();
    }
}

static std::string mapBinOp(const Instruction::BinaryOps &Opcode,
                            const TcgV &Src0, const TcgV &Src1) {
    const bool IsImmediate =
        (Src0.Kind == IrImmediate or Src1.Kind == IrImmediate);
    const bool IsPtr = (Opcode == Instruction::Add and
                        (Src0.Kind == IrPtr or Src1.Kind == IrPtr));
    assert(IsImmediate or Src0.TcgSize == Src1.TcgSize);
    std::string Expr = "";
    llvm::raw_string_ostream ExprStream(Expr);

    // Check for valid boolean operations if operating on a boolean
    if (Src0.LlvmSize == 1) {
        assert(Src1.LlvmSize == 1);
        assert(Src0.TcgSize == 32 or Src0.TcgSize == 64);
        assert(Src1.TcgSize == 32 or Src1.TcgSize == 64);
        switch (Opcode) {
        case Instruction::And:
        case Instruction::Or:
        case Instruction::Xor:
            break;
        default:
            abort();
        }
    }

    bool NeedSafe = false;
    switch (Opcode) {
    case Instruction::Add:
        ExprStream << "tcg_gen_add";
        break;
    case Instruction::Sub:
        ExprStream << "tcg_gen_sub";
        break;
    case Instruction::And:
        ExprStream << "tcg_gen_and";
        break;
    case Instruction::Or:
        ExprStream << "tcg_gen_or";
        break;
    case Instruction::Xor:
        ExprStream << "tcg_gen_xor";
        break;
    case Instruction::Mul:
        ExprStream << "tcg_gen_mul";
        break;
    case Instruction::UDiv:
        ExprStream << "tcg_gen_divu";
        break;
    case Instruction::SDiv:
        ExprStream << "tcg_gen_div";
        break;
    case Instruction::AShr:
        ExprStream << "tcg_gen_sar";
        NeedSafe = true;
        break;
    case Instruction::LShr:
        ExprStream << "tcg_gen_shr";
        NeedSafe = true;
        break;
    case Instruction::Shl:
        ExprStream << "tcg_gen_shl";
        NeedSafe = true;
        break;
    default:
        abort();
    }
    NeedSafe = false;

    if (IsImmediate) {
        ExprStream << "i";
    }

    if (IsPtr) {
        ExprStream << "_ptr";
    } else {
        ExprStream << "_i" << (int)Src0.TcgSize;
    }

    if (IsImmediate and NeedSafe) {
        ExprStream << "_safe" << (int)Src0.TcgSize;
    }

    ExprStream.flush();

    return Expr;
}

static std::string mapVecBinOp(const Instruction::BinaryOps &Opcode,
                               const TcgV &Src0, const TcgV &Src1) {
    const bool IsShift = Opcode == Instruction::Shl or
                         Opcode == Instruction::LShr or
                         Opcode == Instruction::AShr;

    std::string Suffix;
    switch (Src1.Kind) {
    case IrPtrToOffset:
        Suffix = (IsShift) ? "v" : "";
        break;
    case IrValue:
        Suffix = "s";
        break;
    case IrImmediate:
        Suffix = "i";
        break;
    default:
        abort();
    }

    switch (Opcode) {
    case Instruction::Add:
        return "add" + Suffix;
    case Instruction::Sub:
        return "sub" + Suffix;
    case Instruction::Mul:
        return "mul" + Suffix;
    case Instruction::And:
        return "and" + Suffix;
    case Instruction::Or:
        return "or" + Suffix;
    case Instruction::Xor:
        return "xor" + Suffix;
    case Instruction::Shl:
        return "shl" + Suffix;
    case Instruction::LShr:
        return "shr" + Suffix;
    case Instruction::AShr:
        return "sar" + Suffix;
    default:
        abort();
    }
}

void TcgEmitter::genSetLabel(const TcgV &L) {
    assert(L.Kind == IrLabel);
    Out << "gen_set_label(" << getName(L) << ");\n";
}

void TcgEmitter::defineNewTemp(const TcgV &T) {
    assert(!T.ConstantExpression);
    if (T.Kind == IrPtrToOffset and !EmittedVectorMem) {
        EmittedVectorMem = true;
        Out << "VectorMem mem = {0};\n";
    }
    Out << getType(T) << " " << getName(T) << " = ";
    switch (T.Kind) {
    case IrValue:
        Out << "tcg_temp_new_i" << (int)T.TcgSize << "();\n";
        break;
    case IrPtr:
        Out << "tcg_temp_new_ptr();\n";
        break;
    case IrPtrToOffset:
        AllocatedVectorMemory += vectorSizeInBytes(T);
        Out << "temp_new_gvec(&mem, " << vectorSizeInBytes(T) << ");\n";
        break;
    case IrLabel:
        Out << "gen_new_label();\n";
        break;
    default:
        abort();
    }
}

void TcgEmitter::genBr(const TcgV &L) {
    assert(L.Kind == IrLabel);
    Out << "tcg_gen_br(" << getName(L) << ");\n";
}

void TcgEmitter::genExtI32I64(const TcgV &Dst, const TcgV &Src) {
    assert(Dst.TcgSize == 64);
    assert(Src.TcgSize == 32);
    emitCallTcg("tcg_gen_ext_i32_i64", {Dst, Src});
}

void TcgEmitter::genExtrlI64I32(const TcgV &Dst, const TcgV &Src) {
    assert(Dst.TcgSize == 32);
    assert(Src.TcgSize == 64);
    emitCallTcg("tcg_gen_extrl_i64_i32", {Dst, Src});
}

void TcgEmitter::genExtuI32I64(const TcgV &Dst, const TcgV &Src) {
    assert(Dst.TcgSize == 64);
    assert(Src.TcgSize == 32);
    emitCallTcg("tcg_gen_extu_i32_i64", {Dst, Src});
}

void TcgEmitter::genExtrhI64I32(const TcgV &Dst, const TcgV &Src) {
    assert(Dst.TcgSize == 32);
    assert(Src.TcgSize == 64);
    emitCallTcg("tcg_gen_extrh_i64_i32", {Dst, Src});
}

void TcgEmitter::genExtract(bool Sign, const TcgV &Dst, const TcgV &Src,
                            const TcgV &Offset, const TcgV &Length) {
    assert(Dst.TcgSize == Src.TcgSize);
    const char *SignStr = (Sign) ? "s" : "";
    const TcgV &MSrc = materialize(Src);
    Out << "if (" << getName(Length) << " > 0) {\n";
    Out << "tcg_gen_" << SignStr << "extract_i" << (int)Dst.TcgSize << "(";
    emitArgListTcg({Dst, MSrc, Offset, Length});
    Out << ");\n";
    Out << "}\n";
}

void TcgEmitter::genDeposit(const TcgV &Dst, const TcgV &Into, const TcgV &From,
                            const TcgV &Offset, const TcgV &Length) {
    assert(Dst.TcgSize == Into.TcgSize);
    assert(Dst.TcgSize == From.TcgSize or From.Kind == IrImmediate);
    Out << "if (" << getName(Offset) << " > 0) {\n";
    Out << "tcg_gen_deposit_i" << (int)Dst.TcgSize << "(";
    const TcgV MInto = materialize(Into);
    const TcgV MLength = materialize(Length);
    emitArgListTcg({Dst, MInto, MLength, From, Offset});
    Out << ");\n";
    Out << "}\n";
}

void TcgEmitter::genPtrToValue(const TcgV &Dst, const TcgV &Src) {
    assert(Dst.Kind == IrValue);
    assert(Src.Kind == IrPtr);
    if (Dst.TcgSize == 64) {
        auto FuncStr = Twine("tcg_gen_ext_ptr_i")
                           .concat(std::to_string(Src.TcgSize))
                           .str();
        emitCallTcg(FuncStr, {Dst, Src});
    } else {
        auto FuncStr = Twine("tcg_gen_trunc_ptr_i")
                           .concat(std::to_string(Src.TcgSize))
                           .str();
        emitCallTcg(FuncStr, {Dst, Src});
    }
}

void TcgEmitter::genValueToPtr(const TcgV &Dst, const TcgV &Src) {
    assert(Dst.Kind == IrPtr);
    assert(Src.Kind == IrValue);
    if (Src.TcgSize == 64) {
        auto FuncStr = Twine("tcg_gen_trunc_i")
                           .concat(Twine(Src.TcgSize))
                           .concat("_ptr")
                           .str();
        emitCallTcg(FuncStr, {Dst, Src});
    } else {
        auto FuncStr = Twine("tcg_gen_ext_i")
                           .concat(Twine(Src.TcgSize))
                           .concat("_ptr")
                           .str();
        emitCallTcg(FuncStr, {Dst, Src});
    }
}

void TcgEmitter::genConcat(const TcgV &Dst, const TcgV &Src1,
                           const TcgV &Src2) {
    assert(Dst.TcgSize == 64);
    assert(Src1.TcgSize == 32);
    assert(Src2.TcgSize == 32);
    emitCallTcg("tcg_gen_concat_i32_i64", {Dst, Src1, Src2});
}

void TcgEmitter::genMov(const TcgV &Dst, const TcgV &Src) {
    assert(Dst.TcgSize == Src.TcgSize);
    Out << "tcg_gen_mov_i" << (int)Dst.TcgSize << "(" << getName(Dst) << ", "
        << getName(Src) << ");\n";
}

void TcgEmitter::genMovPtr(const TcgV &Dst, const TcgV &Src) {
    assert(Dst.TcgSize == Src.TcgSize);
    assert(Dst.Kind == IrPtr);
    assert(Src.Kind == IrPtr);
    Out << "tcg_gen_mov_ptr(" << getName(Dst) << ", " << getName(Src) << ");\n";
}

void TcgEmitter::genAddPtr(const TcgV &Dst, const TcgV &Ptr,
                           const TcgV &Offset) {
    assert(Ptr.Kind == IrPtr);
    switch (Offset.Kind) {
    case IrPtrToOffset:
    case IrImmediate: {
        emitCallTcg("tcg_gen_addi_ptr", {Dst, Ptr, Offset});
    } break;
    case IrPtr: {
        emitCallTcg("tcg_gen_add_ptr", {Dst, Ptr, Offset});
    } break;
    case IrValue: {
        uint32_t TcgTargetPtrSize = 64;
        auto OffsetPtr =
            TcgV::makeTemp(TcgTargetPtrSize, TcgTargetPtrSize, IrPtr);
        defineNewTemp(OffsetPtr);
        genValueToPtr(OffsetPtr, Offset);
        emitCallTcg("tcg_gen_add_ptr", {Dst, Ptr, OffsetPtr});
    } break;
    default:
        abort();
    }
}

void TcgEmitter::genBinOp(const TcgV &Dst, const Instruction::BinaryOps Opcode,
                          const TcgV &Src0, const TcgV &Src1) {
    auto OpStr = mapBinOp(Opcode, Src0, Src1);
    emitCallTcg(OpStr, {Dst, Src0, Src1});
}

void TcgEmitter::genMovI(const TcgV &Dst, const TcgV &Src) {
    assert(Src.Kind == IrImmediate);
    Out << "tcg_gen_movi_i" << (int)Dst.TcgSize << "(" << getName(Dst) << ", "
        << getName(Src) << ");\n";
}

void TcgEmitter::genMovcond(const CmpInst::Predicate &Pred, const TcgV &Ret,
                            const TcgV &C1, const TcgV &C2, const TcgV &V1,
                            const TcgV &V2) {
    assert(Ret.TcgSize == C1.TcgSize);
    assert(Ret.TcgSize == C2.TcgSize);
    assert(Ret.TcgSize == V1.TcgSize);
    assert(Ret.TcgSize == V2.TcgSize);
    const TcgV mC1 = materialize(C1);
    const TcgV mC2 = materialize(C2);
    const TcgV mV1 = materialize(V1);
    const TcgV mV2 = materialize(V2);
    Out << "tcg_gen_movcond_i" << (int)Ret.TcgSize << '(' << mapPredicate(Pred)
        << ", ";
    emitArgListTcg({Ret, mC1, mC2, mV1, mV2});
    Out << ");\n";
}

void TcgEmitter::genSetcond(const CmpInst::Predicate &Pred, const TcgV &Dst,
                            const TcgV &Op1, const TcgV &Op2) {
    assert(Op1.TcgSize == Op2.TcgSize);
    assert(Op1.TcgSize == Dst.TcgSize);
    assert(Op1.TcgSize == 32 or Op1.TcgSize == 64);
    Out << "tcg_gen_setcond_i" << (int)Dst.TcgSize << "(" << mapPredicate(Pred)
        << ", " << getName(Dst) << ", " << getName(Op1) << ", " << getName(Op2)
        << ");\n";
}

void TcgEmitter::genSetcondI(const CmpInst::Predicate &Pred, const TcgV &Dst,
                             const TcgV &Op1, const TcgV &Op2) {
    assert(Op1.TcgSize == Dst.TcgSize);
    assert(Op1.TcgSize == 32 or Op1.TcgSize == 64);
    assert(Dst.Kind != IrImmediate && Op1.Kind != IrImmediate &&
           Op2.Kind == IrImmediate);
    Out << "tcg_gen_setcondi_i" << (int)Dst.TcgSize << "(" << mapPredicate(Pred)
        << ", " << getName(Dst) << ", " << getName(Op1) << ", " << getName(Op2)
        << ");\n";
}

void TcgEmitter::genBrcond(const CmpInst::Predicate &Pred, const TcgV &Arg1,
                           const TcgV &Arg2, const TcgV &Label) {
    assert(Arg1.TcgSize == Arg2.TcgSize);
    assert(Arg1.TcgSize == 32 || Arg1.TcgSize == 64);
    assert(Label.Kind == IrLabel);
    if (Arg2.Kind == IrImmediate) {
        Out << "tcg_gen_brcondi_i" << (int)Arg1.TcgSize;
    } else {
        Out << "tcg_gen_brcond_i" << (int)Arg1.TcgSize;
    }
    Out << "(" << mapPredicate(Pred) << ", " << getName(materialize(Arg1))
        << ", " << getName(Arg2) << ", " << getName(Label) << ");\n";
}

void TcgEmitter::genGuestLoad(const TcgV &Dst, const TcgV &Ptr,
                              const char *MemOpStr) {
    assert(Dst.Kind == IrValue);
    assert(Ptr.Kind != IrImmediate);
    const auto MPtr = materialize(Ptr);
    Out << "tcg_gen_qemu_ld_i" << (int)Dst.TcgSize << "(";
    emitArgListTcg({Dst, MPtr, mmuindex()});
    Out << ", " << MemOpStr << ");\n";
}

void TcgEmitter::genGuestStore(const TcgV &Ptr, const TcgV &Src,
                               const char *MemOpStr) {
    assert(Src.Kind == IrValue);
    assert(Ptr.Kind != IrImmediate);
    const auto MPtr = materialize(Ptr);
    Out << "tcg_gen_qemu_st_i" << (int)Src.TcgSize << "(";
    emitArgListTcg({Src, MPtr, mmuindex()});
    Out << ", " << MemOpStr << ");\n";
}

void TcgEmitter::genHostLoad(const TcgV &Dst, const TcgV &Ptr,
                             uint64_t Offset) {
    assert(Ptr.Kind == IrPtr);
    // First output the correct tcg function for the widths of Dst
    if (Dst.LlvmSize < Dst.TcgSize) {
        Out << "tcg_gen_ld" << (int)Dst.LlvmSize << "u_i" << (int)Dst.TcgSize;
    } else {
        Out << "tcg_gen_ld_i" << (int)Dst.TcgSize;
    }
    // Then emit params
    Out << "(" << getName(Dst) << ", " << getName(Ptr) << ", " << Offset
        << ");\n";
}

void TcgEmitter::genHostLoadFromVec(const TcgV &Dst, const TcgV &Offset) {
    // First output the correct tcg function for the widths of Dst
    if (Dst.LlvmSize < Dst.TcgSize) {
        Out << "tcg_gen_ld" << (int)Dst.LlvmSize << "u_i" << (int)Dst.TcgSize;
    } else {
        Out << "tcg_gen_ld_i" << (int)Dst.TcgSize;
    }
    // Then emit params, for the pointer argument we use the global tcg_env,
    // as all vectors are stored in the CPU state.
    Out << "(" << getName(Dst) << ", tcg_env" << ", " << getName(Offset)
        << ");\n";
}

void TcgEmitter::genHostStore(const TcgV &Ptr, const TcgV &Src,
                              uint64_t Offset) {
    assert(Ptr.Kind == IrPtr);
    // First output the correct tcg function for the widths of Dst
    if (Src.LlvmSize < Src.TcgSize) {
        Out << "tcg_gen_st" << (int)Src.LlvmSize << "_i" << (int)Src.TcgSize;
    } else {
        Out << "tcg_gen_st_i" << (int)Src.TcgSize;
    }
    // Then emit params
    Out << "(" << getName(Src) << ", " << getName(Ptr) << ", " << Offset
        << ");\n";
}
void TcgEmitter::genFunnelShl(const TcgV &Dst, const TcgV &Src0,
                              const TcgV &Src1, const TcgV &Shift) {
    assert(Src0.TcgSize == Dst.TcgSize);
    assert(Src1.TcgSize == Dst.TcgSize);
    assert(Shift.TcgSize == Dst.TcgSize);

    if (Dst.TcgSize == 32) {
        auto Temp = TcgV::makeTemp(64, 64, IrValue);
        defineNewTemp(Temp);
        genConcat(Temp, Src1, Src0);

        if (Shift.Kind == IrImmediate) {
            genBinOp(Temp, Instruction::Shl, Temp, Shift);
        } else {
            auto Ext = TcgV::makeTemp(64, 64, IrValue);
            defineNewTemp(Ext);
            genExtuI32I64(Ext, Shift);
            genBinOp(Temp, Instruction::Shl, Temp, Ext);
        }

        genExtrhI64I32(Dst, Temp);
    } else if (Dst.TcgSize == 64) {
        const TcgV ASrc0 = materialize(Src0);
        const TcgV ASrc1 = materialize(Src1);
        const TcgV AShift = materialize(Shift);
        genCallHelper("helper_fshl_i64", {Dst, ASrc0, ASrc1, AShift});
    }
}

void TcgEmitter::genBitreverse(const TcgV &Dst, const TcgV &Src) {
    auto FuncName = Twine("helper_bitreverse")
                        .concat(Twine((int)Dst.LlvmSize))
                        .concat("_i")
                        .concat(Twine((int)Src.TcgSize))
                        .str();
    genCallHelper(FuncName, {Dst, Src});
}

void TcgEmitter::genCountLeadingZeros(const TcgV &Dst, const TcgV &Src) {
    assert(Dst.TcgSize == Src.TcgSize);
    Out << "tcg_gen_clzi_i" << (int)Dst.TcgSize << "(" << getName(Dst) << ", "
        << getName(Src) << ", " << (int)Src.TcgSize << ");\n";
}

void TcgEmitter::genCountTrailingZeros(const TcgV &Dst, const TcgV &Src) {
    assert(Dst.TcgSize == Src.TcgSize);
    Out << "tcg_gen_ctzi_i" << (int)Dst.TcgSize << "(" << getName(Dst) << ", "
        << getName(Src) << ", " << (int)Src.TcgSize << ");\n";
}

void TcgEmitter::genCountOnes(const TcgV &Dst, const TcgV &Src) {
    assert(Dst.TcgSize == Src.TcgSize);
    Out << "tcg_gen_ctpop_i" << (int)Dst.TcgSize << "(" << getName(Dst) << ", "
        << getName(Src) << ");\n";
}

void TcgEmitter::genByteswap(const TcgV &Dst, const TcgV &Src) {
    assert(Dst.TcgSize == Src.TcgSize);
    Out << "tcg_gen_bswap" << (int)Dst.TcgSize << "_i" << (int)Src.TcgSize
        << "(" << getName(Dst) << ", " << getName(Src) << ");\n";
}

void TcgEmitter::genUnsignedSatSub(const TcgV &Dst, const TcgV &Src0,
                                   const TcgV &Src1) {
    Out << "tcg_gen_ussub" << "_i" << (int)Dst.TcgSize << "(" << getName(Dst)
        << ", " << getName(Src0) << ", " << getName(Src1) << ");\n";
}

inline TcgVKind opKind(const TcgV &Dst, const TcgV &Src) {
    return (Dst.Kind == IrPtr) ? Src.Kind : Dst.Kind;
}

void TcgEmitter::genVecBinOpStr(StringRef Op, const TcgV &Dst, const TcgV &Src0,
                                const TcgV &Src1) {
    // Use the first source operand to deduce operation size,
    // second argument might be an immediate, and destination
    // is of pointer type.
    assert(opKind(Dst, Src0) == IrPtrToOffset);
    const uint32_t VectorSizeInBytes = vectorSizeInBytes(Src0);
    Out << "tcg_gen_gvec_";
    Out << Op;
    Out << "(MO_" << (int)Src0.LlvmSize << ", " << getName(Dst) << ", "
        << getName(Src0) << ", " << getName(Src1) << ", " << VectorSizeInBytes
        << ", " << VectorSizeInBytes << ");\n";
    // Track number of vector operations
    ++NumVectorInstructions;
}

void TcgEmitter::genVecBinOp(const Instruction::BinaryOps Opcode,
                             const TcgV &Dst, const TcgV &Src0,
                             const TcgV &Src1) {
    genVecBinOpStr(mapVecBinOp(Opcode, Src0, Src1), Dst, Src0, Src1);
}

void TcgEmitter::genVecSignedSatAdd(const TcgV &Dst, const TcgV &Src0,
                                    const TcgV &Src1) {
    genVecBinOpStr("ssadd", Dst, Src0, Src1);
}

void TcgEmitter::genVecSignedSatSub(const TcgV &Dst, const TcgV &Src0,
                                    const TcgV &Src1) {
    genVecBinOpStr("sssub", Dst, Src0, Src1);
}

void TcgEmitter::genVecUnsignedSatSub(const TcgV &Dst, const TcgV &Src0,
                                      const TcgV &Src1) {
    genVecBinOpStr("ussub", Dst, Src0, Src1);
}

void TcgEmitter::genVecSignedMax(const TcgV &Dst, const TcgV &Src0,
                                 const TcgV &Src1) {
    switch (opKind(Dst, Src0)) {
    case IrValue: {
        const TcgV MSrc0 = materialize(Src0);
        const TcgV MSrc1 = materialize(Src1);
        Out << "tcg_gen_smax_i" << (int)Dst.TcgSize << "(" << getName(Dst)
            << ", " << getName(MSrc0) << ", " << getName(MSrc1) << ");\n";
    } break;
    case IrPtrToOffset: {
        genVecBinOpStr("smax", Dst, Src0, Src1);
    } break;
    default:
        abort();
    }
}

void TcgEmitter::genVecUnsignedMax(const TcgV &Dst, const TcgV &Src0,
                                   const TcgV &Src1) {
    switch (opKind(Dst, Src0)) {
    case IrValue: {
        const TcgV MSrc0 = materialize(Src0);
        const TcgV MSrc1 = materialize(Src1);
        Out << "tcg_gen_umax_i" << (int)Dst.TcgSize << "(" << getName(Dst)
            << ", " << getName(MSrc0) << ", " << getName(MSrc1) << ");\n";
    } break;
    case IrPtrToOffset: {
        genVecBinOpStr("umax", Dst, Src0, Src1);
    } break;
    default:
        abort();
    }
}

void TcgEmitter::genVecSignedMin(const TcgV &Dst, const TcgV &Src0,
                                 const TcgV &Src1) {
    switch (opKind(Dst, Src0)) {
    case IrValue: {
        const TcgV MSrc0 = materialize(Src0);
        const TcgV MSrc1 = materialize(Src1);
        Out << "tcg_gen_smin_i" << (int)Dst.TcgSize << "(" << getName(Dst)
            << ", " << getName(MSrc0) << ", " << getName(MSrc1) << ");\n";
    } break;
    case IrPtrToOffset: {
        genVecBinOpStr("smin", Dst, Src0, Src1);
    } break;
    default:
        abort();
    }
}

void TcgEmitter::genVecUnsignedMin(const TcgV &Dst, const TcgV &Src0,
                                   const TcgV &Src1) {
    switch (opKind(Dst, Src0)) {
    case IrValue: {
        const TcgV MSrc0 = materialize(Src0);
        const TcgV MSrc1 = materialize(Src1);
        Out << "tcg_gen_umin_i" << (int)Dst.TcgSize << "(" << getName(Dst)
            << ", " << getName(MSrc0) << ", " << getName(MSrc1) << ");\n";
    } break;
    case IrPtrToOffset: {
        genVecBinOpStr("umin", Dst, Src0, Src1);
    } break;
    default:
        assert(false);
    }
}

void TcgEmitter::genVecMemcpy(const TcgV &Dst, const TcgV &Src,
                              const TcgV &Size) {
    genVecUnaryCall("tcg_gen_gvec_mov", 8, Dst, Src, Size);
}

void TcgEmitter::genVecMemset(const TcgV &Dst, const TcgV &Src,
                              const TcgV &Size) {
    switch (Src.Kind) {
    case IrValue:
        Out << "tcg_gen_gvec_dup_i" << (int)Src.TcgSize << "(MO_"
            << (int)Src.LlvmSize << ", " << getName(Dst) << ", "
            << getName(Size) << ", " << getName(Size) << ", " << getName(Src)
            << ");\n";
        break;
    case IrImmediate:
        Out << "tcg_gen_gvec_dup_imm" << "(MO_" << (int)Src.LlvmSize << ", "
            << getName(Dst) << ", " << getName(Size) << ", " << getName(Size)
            << ", " << getName(Src) << ");\n";
        break;
    default:
        abort();
    }
    // Track number of vector operations
    ++NumVectorInstructions;
}

void TcgEmitter::genVecSplat(const TcgV &Dst, const TcgV &Src) {
    const uint32_t VectorSizeInBytes = vectorSizeInBytes(Dst);
    const auto Size =
        TcgV::makeImmediate(Twine(VectorSizeInBytes).str(), 64, 64);
    genVecMemset(Dst, Src, Size);
}

void TcgEmitter::genVecArrSplat(const TcgV &Dst, const TcgV &Src) {
    const uint32_t SrcSize = vectorSizeInBytes(Src);
    const uint32_t DstSize = vectorSizeInBytes(Dst);
    const std::string DstName = getName(Dst);
    // NOTE: We are emitting static constant arrays of `uint64_t[]` with the
    // purpose of initializing vectors to these constants using
    // `tcg_gen_gvec_mov_var()`.  This should be equivalent to a vectorized load
    // from a constant pointer into the read-only section of the binary, into a
    // guest vector.  If this is problematic we'll have resort to adding
    // constant vector storage to `env` if needed.
    const std::string ArrData = Twine(DstName).concat("_data").str();
    Out << "static const " << C.intType(false, Src.LlvmSize) << " " << ArrData
        << "[] = " << getName(Src) << ";\n";
    Out << "tcg_gen_gvec_mov_var(MO_" << (int)Src.LlvmSize << ", "
        << getName(getGlobalEnv()) << ", " << DstName << ", tcg_constant_ptr("
        << ArrData << "), 0, " << SrcSize << ", " << DstSize << ");\n";
    // Track number of vector operations
    ++NumVectorInstructions;
}

void TcgEmitter::genVecBitsel(const TcgV &Dst, const TcgV &Cond,
                              const TcgV &Src0, const TcgV &Src1) {
    const uint32_t VectorSizeInBytes = vectorSizeInBytes(Src0);
    Out << "tcg_gen_gvec_bitsel(" << "MO_" << (int)Src0.LlvmSize << ", "
        << getName(Dst) << ", " << getName(Cond) << ", " << getName(Src0)
        << ", " << getName(Src1) << ", " << VectorSizeInBytes << ", "
        << VectorSizeInBytes << ");\n";
    // Track number of vector operations
    ++NumVectorInstructions;
}

void TcgEmitter::genVecCmp(const TcgV &Dst, const CmpInst::Predicate &Pred,
                           const TcgV &Src0, const TcgV &Src1) {
    // NOTE: Return type of a LLVM vector compare is `<128 x i1>`, here the
    // operand type is taken as the return type similar to how `icmp` is
    // mapped.
    const uint32_t VectorSizeInBytes = vectorSizeInBytes(Dst);
    Out << "tcg_gen_gvec_cmp(" << mapPredicate(Pred) << ", " << "MO_"
        << (int)Src0.LlvmSize << ", " << getName(Dst) << ", " << getName(Src0)
        << ", " << getName(Src1) << ", " << VectorSizeInBytes << ", "
        << VectorSizeInBytes << ");\n";
    // Track number of vector operations
    ++NumVectorInstructions;
}

void TcgEmitter::genAbs(const TcgV &Dst, const TcgV &Src) {
    assert(Dst.Kind == Src.Kind);
    assert(Dst.TcgSize == Src.TcgSize);
    switch (Dst.Kind) {
    case IrValue: {
        const auto FuncStr =
            Twine("tcg_gen_abs_i").concat(Twine(Src.TcgSize)).str();
        emitCallTcg(FuncStr, {Dst, Src});
    } break;
    case IrPtrToOffset: {
        auto VectorSize = Dst.LlvmSize * Dst.VectorElementCount / 8;
        Out << "tcg_gen_gvec_abs(" << "MO_" << (int)Src.LlvmSize << ", "
            << getName(Dst) << ", " << getName(Src) << ", " << VectorSize
            << ", " << VectorSize << ");\n";
        // Track number of vector operations
        ++NumVectorInstructions;
    } break;
    default:
        abort();
    }
}

void TcgEmitter::genVecNot(const TcgV &Dst, const TcgV &Src) {
    const uint32_t VectorSize = Dst.LlvmSize * Dst.VectorElementCount / 8;
    Out << "tcg_gen_gvec_not(MO_" << (int)Src.LlvmSize << ", " << getName(Dst)
        << ", " << getName(Src) << ", " << VectorSize << ", " << VectorSize
        << ");\n";
    // Track number of vector operations
    ++NumVectorInstructions;
}

void TcgEmitter::genVecSizeChange(StringRef Name, uint8_t DstElementBits,
                                  const TcgV &Dst, const TcgV &Src) {
    auto SrcSize = vectorSizeInBytes(Src);
    Out << "gen_vec_" << Name << "_" << (int)Src.LlvmSize << "_"
        << (int)DstElementBits << "(" << getName(Dst) << ", " << getName(Src)
        << ", " << SrcSize << ");\n";
    // Track number of vector operations
    ++NumVectorInstructions;
    // Indicates definitions of gen_helper_vec_[zext|trunc_sext] need to be
    // emitted.
    NeedVectorSizeChangeOps = true;
}

void TcgEmitter::genVecTrunc(uint8_t DstElementBits, const TcgV &Dst,
                             const TcgV &Src) {
    genVecSizeChange("trunc", DstElementBits, Dst, Src);
}

void TcgEmitter::genVecSext(uint8_t DstElementBits, const TcgV &Dst,
                            const TcgV &Src) {
    genVecSizeChange("sext", DstElementBits, Dst, Src);
}

void TcgEmitter::genVecZext(uint8_t DstElementBits, const TcgV &Dst,
                            const TcgV &Src) {
    genVecSizeChange("zext", DstElementBits, Dst, Src);
}

static inline size_t roundToMultiple(size_t x, size_t multiple) {
    return multiple * ((x + multiple - 1) / multiple);
}

std::string CEmitter::intType(bool Signed, uint8_t LlvmSize) {
    return Twine((Signed) ? "int" : "uint")
        .concat(Twine(roundToMultiple(LlvmSize, 8)))
        .concat("_t")
        .str();
}

inline StringRef mapCPredicate(const CmpInst::Predicate &Pred) {
    switch (Pred) {
    case CmpInst::ICMP_EQ:
        return "==";
    case CmpInst::ICMP_NE:
        return "!=";
    case CmpInst::ICMP_UGT:
        return ">";
    case CmpInst::ICMP_UGE:
        return ">=";
    case CmpInst::ICMP_ULT:
        return "<";
    case CmpInst::ICMP_ULE:
        return "<=";
    case CmpInst::ICMP_SGT:
        return ">";
    case CmpInst::ICMP_SGE:
        return ">=";
    case CmpInst::ICMP_SLT:
        return "<";
    case CmpInst::ICMP_SLE:
        return "<=";
    default:
        abort();
    }
}

inline bool predicateNeedsSignCast(const CmpInst::Predicate &Pred) {
    switch (Pred) {
    case CmpInst::ICMP_EQ:
    case CmpInst::ICMP_NE:
    case CmpInst::ICMP_UGT:
    case CmpInst::ICMP_UGE:
    case CmpInst::ICMP_ULT:
    case CmpInst::ICMP_ULE:
        return false;
    case CmpInst::ICMP_SGT:
    case CmpInst::ICMP_SGE:
    case CmpInst::ICMP_SLT:
    case CmpInst::ICMP_SLE:
        return true;
    default:
        abort();
    }
}

enum BinOpSrcCast {
    CastNone,
    CastSigned,
    CastUnsigned,
};

std::string CEmitter::mapBinOp(const Instruction::BinaryOps &Opcode,
                               const TcgV &Src0, const TcgV &Src1) {
    assert(Src0.Kind == IrImmediate and Src1.Kind == IrImmediate);
    std::string Op;
    BinOpSrcCast CastSrc0 = CastNone;
    BinOpSrcCast CastSrc1 = CastNone;
    switch (Opcode) {
    case Instruction::Add:
        Op = "+";
        break;
    case Instruction::And:
        Op = "&";
        break;
    case Instruction::AShr:
        CastSrc0 = CastSigned;
        Op = ">>";
        break;
    case Instruction::LShr:
        CastSrc0 = CastUnsigned;
        Op = ">>";
        break;
    case Instruction::Shl:
        Op = "<<";
        break;
    case Instruction::Mul:
        Op = "*";
        break;
    case Instruction::UDiv:
        CastSrc0 = CastUnsigned;
        CastSrc1 = CastUnsigned;
        Op = "/";
        break;
    case Instruction::SDiv:
        CastSrc0 = CastSigned;
        CastSrc1 = CastSigned;
        Op = "/";
        break;
    case Instruction::Or:
        Op = "|";
        break;
    case Instruction::Sub:
        Op = "-";
        break;
    case Instruction::Xor:
        Op = "^";
        break;
    default:
        abort();
    }

    std::string Expr = "";
    llvm::raw_string_ostream ExprStream(Expr);
    ExprStream << "(";
    if (CastSrc0 != CastNone) {
        ExprStream << "(" << intType(CastSrc0 == CastSigned, Src0.LlvmSize)
                   << ") ";
    }
    ExprStream << getName(Src0) << " " << Op << " ";
    if (CastSrc1 != CastNone) {
        ExprStream << "(" << intType(CastSrc1 == CastSigned, Src1.LlvmSize)
                   << ") ";
    }
    ExprStream << getName(Src1) << ")";
    ExprStream.flush();

    return Expr;
}

void CEmitter::ifcond(const CmpInst::Predicate &Pred, const TcgV &Arg1,
                      const TcgV &Arg2) {
    Out << "if (" << getName(Arg1) << " " << mapCPredicate(Pred) << " "
        << getName(Arg2) << ") {\n";
}

void CEmitter::ptrAdd(TcgV &Dst, const TcgV &Ptr, const TcgV &Offset) {
    assert(Offset.Kind == IrImmediate);
    switch (Ptr.Kind) {
    case IrImmediate: {
        std::string Expr = "";
        llvm::raw_string_ostream ExprStream(Expr);
        ExprStream << "(" << intType(false, Ptr.TcgSize) << " *) ((uintptr_t) "
                   << getName(Ptr) << " + " << getName(Offset) << ")";
        ExprStream.flush();
        Dst = TcgV::makeImmediate(Expr, Ptr.TcgSize, Ptr.LlvmSize);
    } break;
    case IrPtrToOffset: {
        std::string Expr = "";
        llvm::raw_string_ostream ExprStream(Expr);
        ExprStream << "(" << getName(Ptr) << " + " << getName(Offset) << ")";
        ExprStream.flush();
        Dst.Kind = IrPtrToOffset;
        Dst.Name = Expr;
        Dst.ConstantExpression = true;
    } break;
    default:
        abort();
    }
}

TcgV CEmitter::ternary(const TcgV &Cond, const TcgV &True, const TcgV &False) {
    assert(Cond.Kind == IrImmediate);
    std::string Expr = "";
    llvm::raw_string_ostream ExprStream(Expr);
    ExprStream << "(" << getName(Cond) << " ? " << getName(True) << " : "
               << getName(False) << ")";
    ExprStream.flush();
    return TcgV::makeImmediate(Expr, True.TcgSize, True.LlvmSize);
}

TcgV CEmitter::deref(const TcgV &Ptr, uint32_t LlvmSize, uint32_t TcgSize) {
    assert(Ptr.Kind == IrImmediate);
    std::string Expr = Twine("*").concat(getName(Ptr)).str();
    return TcgV::makeImmediate(Expr, TcgSize, LlvmSize);
}

TcgV CEmitter::compare(const CmpInst::Predicate &Pred, const TcgV &Lhs,
                       const TcgV &Rhs) {
    assert(Lhs.Kind == IrImmediate and Rhs.Kind == IrImmediate);
    const bool NeedsCast = predicateNeedsSignCast(Pred);
    const std::string LhsCast =
        (NeedsCast) ? "(" + intType(true, Lhs.LlvmSize) + ")" : "";
    const std::string RhsCast =
        (NeedsCast) ? "(" + intType(true, Rhs.LlvmSize) + ")" : "";
    std::string Expr = "";
    llvm::raw_string_ostream ExprStream(Expr);
    ExprStream << "(" << LhsCast << getName(Lhs) << " " << mapCPredicate(Pred)
               << " " << RhsCast << getName(Rhs) << ")";
    ExprStream.flush();
    return TcgV::makeImmediate(Expr, Lhs.TcgSize, 1);
}

TcgV CEmitter::extend(bool Signed, const TcgV &V, uint32_t LlvmSize,
                      uint32_t TcgSize) {
    assert(V.Kind == IrImmediate or
           (V.ConstantExpression and V.Kind == IrValue));
    std::string Expr = "";
    llvm::raw_string_ostream ExprStream(Expr);
    ExprStream << "((" << intType(Signed, LlvmSize) << ") ("
               << intType(Signed, V.LlvmSize) << ") " << getName(V) << ")";
    ExprStream.flush();
    return TcgV::makeImmediate(Expr, TcgSize, LlvmSize);
}

TcgV CEmitter::binop(Instruction::BinaryOps Opcode, const TcgV &Src0,
                     const TcgV &Src1) {
    std::string Op = mapBinOp(Opcode, Src0, Src1);
    uint32_t LargestLlvmSize = std::max(Src0.LlvmSize, Src1.LlvmSize);
    uint32_t LargestTcgSize = llvmToTcgSize(LargestLlvmSize);
    return TcgV::makeImmediate(Op, LargestTcgSize, LargestLlvmSize);
}

void emitVectorMem(raw_ostream &Out) {
    Out << "typedef struct VectorMem {\n";
    Out << "    uint32_t allocated;\n";
    Out << "} VectorMem;\n\n";

    Out << "static intptr_t temp_new_gvec(VectorMem *mem, uint32_t size)\n";
    Out << "{\n";
    Out << "    uint32_t off = ROUND_UP(mem->allocated, size);\n";
    Out << "    g_assert(off + size <= STRUCT_ARRAY_SIZE(CPUArchState, "
           "tmp_vmem));\n";
    Out << "    mem->allocated = off + size;\n";
    Out << "    return offsetof(CPUArchState, " << TempVectorBlock
        << ") + off;\n";
    Out << "}\n";
}

static void emitVectorSizeChangeHelper(raw_ostream &OutSource,
                                       raw_ostream &OutHeader, StringRef Name,
                                       StringRef IntPrefix, int SrcSize,
                                       int DstSize) {
    const std::string NameWithTypes =
        (Twine("vec_") + Name + "_" + Twine(SrcSize) + "_" + Twine(DstSize))
            .str();

    // Emit helper declarations.
    OutHeader << "DEF_HELPER_FLAGS_3(" << NameWithTypes
              << ", TCG_CALL_NO_RWG, void, ptr, ptr, i32)\n";

    // Emit helper definitions.
    OutSource << "void HELPER(" << NameWithTypes
              << ")(void *d, void *a, uint32_t size)\n{\n";
    OutSource << "for (intptr_t i = 0; i < (size / sizeof(" << IntPrefix
              << SrcSize << "_t)); ++i) {\n";
    OutSource << IntPrefix << SrcSize << "_t aa = *((" << IntPrefix << SrcSize
              << "_t *) a + i);\n";
    OutSource << "*((" << IntPrefix << DstSize << "_t *) d + i) = aa;\n";
    OutSource << "}\n";
    OutSource << "}\n\n";

    // Emit gen_vec_*() function invoking helper functions.
    OutSource << "static inline void G_GNUC_UNUSED gen_" << NameWithTypes
              << "(intptr_t dofs, intptr_t aofs, uint32_t size)\n{\n";
    OutSource << "TCGv_ptr d = tcg_temp_new_ptr();\n";
    OutSource << "TCGv_ptr a = tcg_temp_new_ptr();\n";
    OutSource << "tcg_gen_addi_ptr(d, tcg_env, dofs);\n";
    OutSource << "tcg_gen_addi_ptr(a, tcg_env, aofs);\n";
    OutSource << "gen_helper_" << NameWithTypes
              << "(d, a, tcg_constant_i32(size));\n";
    OutSource << "}\n\n";
}

static void emitVectorIndex(raw_ostream &OutSource, const VectorLayout &VL,
                            size_t LaneSize) {
    const size_t LanesPerColumn = 64 / LaneSize;
    const size_t ColumnsPerBlock = VL.BlockBytes / 8;
    OutSource << "inline size_t ind_" << LaneSize << "(size_t i) {\n";
    OutSource << "const size_t c = i / " << LanesPerColumn << ";\n";
    OutSource << "const size_t b = c / " << ColumnsPerBlock << ";\n";
    OutSource << "const size_t ci = i % " << LanesPerColumn << ";\n";
    OutSource << "const size_t bc = c % " << ColumnsPerBlock << ";\n";
    OutSource << "return " << (8 * VL.BlockBytes) / LaneSize << " * b";
    if (VL.HostBigEndian ^ (VL.Lane0 == MostSignificant)) {
        OutSource << " + " << LanesPerColumn << " * (" << ColumnsPerBlock - 1
                  << " - bc)";
    } else {
        OutSource << " + " << LanesPerColumn << " * bc";
    }
    if (VL.HostBigEndian ^ (VL.Lane0 == MostSignificant)) {
        OutSource << " + (" << LanesPerColumn - 1 << " - ci);\n";
    } else {
        OutSource << " + ci;\n";
    }
    OutSource << "}\n\n";
}

void emitVectorSizeChangeOps(raw_ostream &OutSource, raw_ostream &OutHeader,
                             const VectorLayout &VL) {
    OutSource << "#define HELPER_H \"helper-to-tcg-support-helpers.h\"\n";
    OutSource << "#include \"exec/helper-proto-common.h\"\n";
    OutSource << "#include \"exec/helper-proto.h.inc\"\n";
    OutSource << "#include \"exec/helper-gen-common.h\"\n";
    OutSource << "#include \"exec/helper-gen.h.inc\"\n\n";

    const uint8_t Sizes[] = {8, 16, 32, 64};

    for (uint8_t Size : Sizes) {
        emitVectorIndex(OutSource, VL, Size);
    }

    for (uint8_t SmallSize : Sizes) {
        for (uint8_t LargeSize : Sizes) {
            if (SmallSize >= LargeSize) {
                continue;
            }
            emitVectorSizeChangeHelper(OutSource, OutHeader, "trunc", "uint",
                                       LargeSize, SmallSize);
            emitVectorSizeChangeHelper(OutSource, OutHeader, "zext", "uint",
                                       SmallSize, LargeSize);
            emitVectorSizeChangeHelper(OutSource, OutHeader, "sext", "int",
                                       SmallSize, LargeSize);
        }
    }
}
