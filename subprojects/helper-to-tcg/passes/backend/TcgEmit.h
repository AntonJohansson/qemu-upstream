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

#pragma once

#include "CmdLineOptions.h"
#include "TcgType.h"

#include <llvm/ADT/StringRef.h>
#include <llvm/ADT/Twine.h>
#include <llvm/IR/InstrTypes.h> // for CmpInst::Predicate
#include <llvm/IR/Instruction.h>
#include <llvm/IR/Value.h>
#include <llvm/Support/raw_ostream.h>

#include <string>

using llvm::CmpInst;
using llvm::Instruction;
using llvm::raw_ostream;
using llvm::SmallVector;
using llvm::StringRef;
using llvm::Twine;
using llvm::Type;
using llvm::Value;

class CEmitter;

struct VectorLayout;

inline std::string getName(const TcgV &V) {
    if (V.HasName or V.ConstantExpression) {
        return V.Name;
    } else {
        switch (V.Kind) {
        case IrImmediate:
            return (!V.Name.empty()) ? V.Name
                                     : Twine("i").concat(Twine(V.Id)).str();
        case IrValue:
            return Twine("tmp").concat(Twine(V.Id)).str();
        // case IrEnv:
        //     return "env";
        case IrPtr:
            return Twine("ptr").concat(Twine(V.Id)).str();
        case IrPtrToOffset:
            return Twine("vec").concat(Twine(V.Id)).str();
        case IrLabel:
            return Twine("label").concat(Twine(V.Id)).str();
        default:
            abort();
        };
    }
}

class TcgEmitter {
    raw_ostream &Out;
    CEmitter &C;
    size_t AllocatedVectorMemory = 0;
    size_t NumVectorInstructions = 0;
    bool EmittedVectorMem = false;

    void genVecUnaryCall(StringRef Name, int ElementSize, const TcgV &Dst,
                         const TcgV &Src, const TcgV &Size);
    void genVecBinaryCall(StringRef Name, int ElementSize, const TcgV &Dst,
                          const TcgV &Src0, const TcgV &Src1, size_t Size);
    void genVecSizeChange(StringRef Name, uint8_t DstElementBits,
                          const TcgV &Dst, const TcgV &Src);

  public:
    bool NeedVectorSizeChangeOps = false;

    TcgEmitter(raw_ostream &Out, CEmitter &C) : Out(Out), C(C) {}

    inline size_t allocatedVectorMemory() const {
        return AllocatedVectorMemory;
    }
    inline size_t numVectorInstructions() const {
        return NumVectorInstructions;
    }

    const TcgV getGlobalEnv() {
        return TcgV::makeConstantExpression("tcg_env", GuestPtrSize,
                                            GuestPtrSize, IrPtr);
    }

    const TcgV getDisasContext() {
        return TcgV::makeConstantExpression("ctx", GuestPtrSize, GuestPtrSize,
                                            IrPtr);
    }

    // String representation of types
    const std::string getType(const TcgV &Value);

    inline const TcgV materialize(const TcgV &Value) {
        if (Value.Kind != IrImmediate) {
            return Value;
        }
        TcgV M = Value;
        M.Name = Twine("tcg_constant_i")
                     .concat(Twine((int)Value.TcgSize))
                     .concat("(")
                     .concat(getName(Value))
                     .concat(")")
                     .str();
        M.Kind = IrValue;
        M.HasName = true;
        return M;
    }

    template <typename I> void emitArgListTcg(const I Beg, const I End) {
        auto It = Beg;
        if (It != End) {
            Out << getName(*It);
            ++It;
        }
        while (It != End) {
            Out << ", " << getName(*It);
            ++It;
        }
    }

    template <typename I>
    void emitCall(const StringRef &S, const I Beg, const I End) {
        Out << S << '(';
        auto It = Beg;
        if (It != End) {
            Out << *It;
            ++It;
        }
        while (It != End) {
            Out << ", " << *It;
            ++It;
        }
        Out << ");\n";
    }

    template <typename Iterator>
    void emitCallTcg(const StringRef S, Iterator Begin, Iterator End) {
        assert(Begin != End);
        Out << S << '(';
        Out << getName(*Begin);
        ++Begin;
        while (Begin != End) {
            Out << ", " << getName(*Begin);
            ++Begin;
        }
        Out << ");\n";
    }

    inline void emitArgListTcg(const std::initializer_list<TcgV> Args) {
        emitArgListTcg(Args.begin(), Args.end());
    }

    inline void emitCall(const StringRef &S,
                         const std::initializer_list<StringRef> Args) {
        emitCall(S, Args.begin(), Args.end());
    }

    inline void emitCallTcg(const StringRef &S,
                            std::initializer_list<TcgV> Args) {
        emitCallTcg(S, Args.begin(), Args.end());
    }

    inline void genCallHelper(const StringRef &Helper,
                              const std::initializer_list<TcgV> Args) {
        auto Func = Twine("gen_").concat(Helper).str();
        emitCallTcg(Func, Args);
    }

    template <typename I>
    void genCallHelper(const StringRef &Helper, I Beg, I End) {
        auto Func = Twine("gen_").concat(Helper).str();
        emitCallTcg(Func, Beg, End);
    }

    template <typename I>
    void genCallCFunc(const StringRef Name, TcgV Ret, I Beg, I End) {
        if (Ret.Kind != IrInvalid) {
            Out << getName(Ret) << " = ";
        }
        emitCallTcg(Name, Beg, End);
    }

    void genNewLabel();
    void genSetLabel(const TcgV &L);

    void defineNewTemp(const TcgV &Tcg);

    void genBr(const TcgV &L);

    void genExtI32I64(const TcgV &Dst, const TcgV &Src);
    void genExtrlI64I32(const TcgV &Dst, const TcgV &Src);
    void genExtuI32I64(const TcgV &Dst, const TcgV &Src);
    void genExtrhI64I32(const TcgV &Dst, const TcgV &Src);
    void genExtract(bool Sign, const TcgV &Dst, const TcgV &Src,
                    const TcgV &Offset, const TcgV &Length);
    void genDeposit(const TcgV &Dst, const TcgV &Into, const TcgV &From,
                    const TcgV &Offset, const TcgV &Length);

    void genPtrToValue(const TcgV &Dst, const TcgV &Src);
    void genValueToPtr(const TcgV &Dst, const TcgV &Src);

    void genConcat(const TcgV &Dst, const TcgV &Src1, const TcgV &Src2);
    void genMov(const TcgV &Dst, const TcgV &Src);
    void genMovPtr(const TcgV &Dst, const TcgV &Src);
    void genAddPtr(const TcgV &Dst, const TcgV &Ptr, const TcgV &Offset);
    void genBinOp(const TcgV &Dst, const Instruction::BinaryOps Opcode,
                  const TcgV &Src0, const TcgV &Src1);
    void genMovI(const TcgV &Dst, const TcgV &Src);

    void genMovcond(const CmpInst::Predicate &Pred, const TcgV &Ret,
                    const TcgV &C1, const TcgV &C2, const TcgV &V1,
                    const TcgV &V2);
    void genSetcond(const CmpInst::Predicate &Pred, const TcgV &Dst,
                    const TcgV &Op1, const TcgV &Op2);
    void genSetcondI(const CmpInst::Predicate &Pred, const TcgV &Dst,
                     const TcgV &Op1, const TcgV &Op2);
    void genBrcond(const CmpInst::Predicate &Pred, const TcgV &Arg1,
                   const TcgV &Arg2, const TcgV &Label);

    void genGuestLoad(const TcgV &Dst, const TcgV &Ptr, const char *MemOpStr);
    void genGuestStore(const TcgV &Ptr, const TcgV &Src, const char *MemOpStr);
    void genHostLoad(const TcgV &Dst, const TcgV &Ptr, uint64_t Offset);
    void genHostLoadFromVec(const TcgV &Dst, const TcgV &Offset);
    void genHostStore(const TcgV &Ptr, const TcgV &Src, uint64_t Offset);

    void genFunnelShl(const TcgV &Dst, const TcgV &Src0, const TcgV &Src1,
                      const TcgV &Shift);
    void genBitreverse(const TcgV &Dst, const TcgV &Src);
    void genAbs(const TcgV &Dst, const TcgV &Src);
    void genCountLeadingZeros(const TcgV &Dst, const TcgV &Src);
    void genCountTrailingZeros(const TcgV &Dst, const TcgV &Src);
    void genCountOnes(const TcgV &Dst, const TcgV &Src);
    void genByteswap(const TcgV &Dst, const TcgV &Src);
    void genUnsignedSatSub(const TcgV &Dst, const TcgV &Src0, const TcgV &Src1);

    // Vector ops.
    void genVecBinOpStr(StringRef Op, const TcgV &Dst, const TcgV &Src0,
                        const TcgV &Src1);
    void genVecBinOp(const Instruction::BinaryOps Opcode, const TcgV &Dst,
                     const TcgV &Src0, const TcgV &Src1);
    void genVecSignedSatAdd(const TcgV &Dst, const TcgV &Src0,
                            const TcgV &Src1);
    void genVecSignedSatSub(const TcgV &Dst, const TcgV &Src0,
                            const TcgV &Src1);
    void genVecUnsignedSatSub(const TcgV &Dst, const TcgV &Src0,
                              const TcgV &Src1);
    void genVecSignedMax(const TcgV &Dst, const TcgV &Src0, const TcgV &Src1);
    void genVecUnsignedMax(const TcgV &Dst, const TcgV &Src0, const TcgV &Src1);
    void genVecSignedMin(const TcgV &Dst, const TcgV &Src0, const TcgV &Src1);
    void genVecUnsignedMin(const TcgV &Dst, const TcgV &Src0, const TcgV &Src1);
    void genVecMemcpy(const TcgV &Dst, const TcgV &Src, const TcgV &Size);
    void genVecMemset(const TcgV &Dst, const TcgV &Src, const TcgV &Size);
    void genVecSplat(const TcgV &Dst, const TcgV &Src);
    void genVecArrSplat(const TcgV &Dst, const TcgV &Src);
    void genVecBitsel(const TcgV &Dst, const TcgV &Cond, const TcgV &Src0,
                      const TcgV &Src1);
    void genVecCmp(const TcgV &Dst, const CmpInst::Predicate &Pred,
                   const TcgV &Src0, const TcgV &Src1);
    void genVecNot(const TcgV &Dst, const TcgV &Src);
    void genVecTrunc(uint8_t DstElementBits, const TcgV &Dst, const TcgV &Src);
    void genVecSext(uint8_t DstElementBits, const TcgV &Dst, const TcgV &Src);
    void genVecZext(uint8_t DstElementBits, const TcgV &Dst, const TcgV &Src);
};

class CEmitter {
    raw_ostream &Out;

    std::string mapBinOp(const Instruction::BinaryOps &Opcode, const TcgV &Src0,
                         const TcgV &Src1);

  public:
    CEmitter(raw_ostream &Out) : Out(Out) {}

    std::string intType(bool Signed, uint8_t LlvmSize);
    void ptrAdd(TcgV &Dst, const TcgV &Ptr, const TcgV &Offset);
    void ifcond(const CmpInst::Predicate &Pred, const TcgV &Arg1,
                const TcgV &Arg2);
    TcgV ternary(const TcgV &Cond, const TcgV &True, const TcgV &False);
    TcgV deref(const TcgV &Ptr, uint32_t LlvmSize, uint32_t TcgSize);
    TcgV compare(const CmpInst::Predicate &Pred, const TcgV &Src0,
                 const TcgV &Src1);
    TcgV extend(bool Signed, const TcgV &V, uint32_t LlvmSize,
                uint32_t TcgSize);
    TcgV binop(Instruction::BinaryOps Opcode, const TcgV &Src0,
               const TcgV &Src1);
};

void emitVectorMem(raw_ostream &Out);
void emitVectorSizeChangeOps(raw_ostream &OutSource, raw_ostream &OutHeader, const VectorLayout &VL);

inline void emitHelperGen(raw_ostream &Out, StringRef Name, Type *ReturnTy,
                          llvm::ArrayRef<Type *> ArgTys) {
    Out << "extern TCGHelperInfo helper_info_" << Name << ";\n";
    Out << "static inline void gen_helper_" << Name << "(";

    auto emitType = [&](Type *Ty) {
        switch (Ty->getTypeID()) {
        case Type::IntegerTyID:
            Out << "TCGv_i"
                << llvmToTcgSize(
                       llvm::cast<llvm::IntegerType>(Ty)->getBitWidth());
            return true;
        case Type::PointerTyID:
            Out << "TCGv_ptr";
            return true;
        default:
            return false;
        };
    };
    bool HasRet = emitType(ReturnTy);
    if (HasRet) {
        Out << " ret";
    }
    for (int i = 0; i < ArgTys.size(); ++i) {
        if (HasRet or i > 0) {
            Out << ", ";
        }
        assert(emitType(ArgTys[i]));
        Out << " a" << i;
    }
    Out << ")\n{\n";

    Out << "tcg_gen_call" << ArgTys.size() << "(helper_info_" << Name << ".func"
        << ", &helper_info_" << Name << ", ";

    auto emitTemp = [&](Type *Ty, StringRef str) {
        switch (Ty->getTypeID()) {
        case Type::IntegerTyID: {
            Out << "tcgv_i"
                << llvmToTcgSize(
                       llvm::cast<llvm::IntegerType>(Ty)->getBitWidth())
                << "_temp(" << str << ")";
        } break;
        case Type::PointerTyID: {
            Out << "tcgv_ptr_temp(" << str << ")";
        } break;
        default:
            Out << "NULL";
            break;
        };
    };

    emitTemp(ReturnTy, "ret");
    for (int i = 0; i < ArgTys.size(); ++i) {
        Out << ", ";
        emitTemp(ArgTys[i], Twine("a").concat(Twine(i)).str());
    }
    Out << ");\n";
    Out << "}\n";
}
