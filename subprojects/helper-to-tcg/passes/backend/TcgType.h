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

#include <llvm/ADT/StringRef.h>
#include <llvm/Support/raw_ostream.h>

#include <assert.h>
#include <stdint.h>
#include <string>

enum TcgVKind : uint8_t {
    IrInvalid,
    IrValue,
    IrImmediate,
    IrPtr,
    IrPtrToOffset,
    IrLabel,
};

#include <llvm/IR/Module.h>

struct TcgV {
    uint16_t Id = 0;
    std::string Name = "";

    uint32_t TcgSize = 0;
    uint8_t LlvmSize = 0;
    uint8_t VectorElementCount = 0;

    TcgVKind Kind = IrInvalid;

    bool ConstantExpression = false;
    bool HasName = false;

    inline static uint16_t IdCounter = 0;
    static void resetId() { IdCounter = 0; }
    static uint16_t getId() { return IdCounter++; }

    static TcgV makeVector(uint32_t VectorWidthBits, uint32_t ElementWidthBits,
                           uint32_t ElementCount) {
        return TcgV("", VectorWidthBits, ElementWidthBits, ElementCount,
                    IrPtrToOffset);
    }

    static TcgV makeImmediate(llvm::StringRef Name, uint32_t TcgWidth,
                              uint32_t LlvmWidth) {
        return TcgV(Name.str(), TcgWidth, LlvmWidth, 1, IrImmediate);
    }

    static TcgV makeTemp(uint32_t TcgWidth, uint32_t LlvmWidth, TcgVKind Kind) {
        return TcgV("", TcgWidth, LlvmWidth, 1, Kind);
    }

    static TcgV makeConstantExpression(llvm::StringRef Expression,
                                       uint32_t TcgWidth, uint32_t LlvmWidth,
                                       TcgVKind Kind) {
        TcgV Tcg(Expression.str(), TcgWidth, LlvmWidth, 1, Kind);
        Tcg.ConstantExpression = true;
        return Tcg;
    }

    static TcgV makeLabel() { return TcgV("", 32, 32, 1, IrLabel); }

    TcgV() = default;

    TcgV(std::string Name, uint32_t TcgSize, uint32_t LlvmSize,
         uint32_t VectorElementCount, TcgVKind Kind)
        : Id(getId()), Name(Name), TcgSize(TcgSize), LlvmSize(LlvmSize),
          VectorElementCount(VectorElementCount), Kind(Kind) {
        assert(verifySize());
    }

    // We make the following assumptions about TcgSize and LLvmSize:
    //   - TcgSize either 32- or 64-bit;
    //   - LlvmSize either 1-,8-,16-,32-,64-,or 128-bit.
    // We also assume that there are only these valid combinations of
    // (TcgSize, LlvmSize):
    //   - (64, 64) uint64_t
    //   - (64, 1)  bool
    //   - (32, 32) uint32_t
    //   - (32, 16) uint16_t
    //   - (32, 8)  uint8_t
    //   - (32, 1)  bool
    // So we try to fit the variables in the smallest possible TcgSize,
    // with the exception of booleans which need to able to be 64-bit
    // when dealing with conditions.
    bool verifySize() {
        return (LlvmSize == 1 || LlvmSize == 8 || LlvmSize == 16 ||
                LlvmSize == 32 || LlvmSize == 64) &&
               (LlvmSize <= TcgSize);
    }

    bool operator==(const TcgV &Other) const { return Other.Id == Id; }
    bool operator!=(const TcgV &Other) const { return !operator==(Other); }

    inline void dump(llvm::raw_ostream &Out) const {
        Out << "TcgV " << Id;
        if (!Name.empty()) {
            Out << " (" << Name << ")";
        }
        Out << ":\n";
        Out << "  Kind: ";
        switch (Kind) {
        case IrInvalid:
            Out << "IrInvalid\n";
            break;
        case IrValue:
            Out << "IrValue\n";
            break;
        case IrImmediate:
            Out << "IrImmediate\n";
            break;
        case IrPtr:
            Out << "IrPtr\n";
            break;
        case IrPtrToOffset:
            Out << "IrPtrToOffset\n";
            break;
        case IrLabel:
            Out << "IrLabel\n";
            break;
        }
        Out << "  TcgSize: " << TcgSize << "\n";
        Out << "  LlvmSize: " << (int)LlvmSize << "\n";
        Out << "  VectorElementCount: " << (int)VectorElementCount << "\n";
        Out << "  ConstantExpression: " << ConstantExpression << "\n";
    }
};

inline uint64_t llvmToTcgSize(uint64_t LlvmSize) {
    if (LlvmSize <= 32) {
        return 32;
    } else if (LlvmSize <= 64) {
        return 64;
    } else {
        return 128;
    }
}

inline uint32_t vectorSizeInBytes(const TcgV &Vec) {
    assert(Vec.Kind == IrPtrToOffset);
    return Vec.LlvmSize * Vec.VectorElementCount / 8;
}
