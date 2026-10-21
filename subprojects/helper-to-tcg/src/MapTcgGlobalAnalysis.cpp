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

#include "MapTcgGlobalAnalysis.hpp"
#include "CmdLineOptions.hpp"

#include <llvm/IR/Constants.h>
#include <llvm/IR/Module.h>

using namespace llvm;

AnalysisKey MapTcgGlobalAnalysis::Key;

MapTcgGlobalAnalysis::Result
MapTcgGlobalAnalysis::run(Module &M, ModuleAnalysisManager &MAM) {
    Result Mappings;
    auto &ResultTcgGlobalMap = Mappings.Globals;
    auto &TypeIndexMap = Mappings.TypeIndexMap;
    auto *Map = M.getGlobalVariable(TcgGlobalMappingsName);
    if (!Map) {
        return Mappings;
    }

    // In case the `tcg_global_mappings` array is empty,
    // casting to `ConstantArray` will fail, even though it's a
    // `[0 x %struct.cpu_tcg_mapping]`.
    auto *MapElems = dyn_cast<ConstantArray>(Map->getOperand(0));
    if (!MapElems) {
        return Mappings;
    }

    for (auto Row : MapElems->operand_values()) {
        auto *ConstRow = cast<ConstantStruct>(Row);

        // Get code string
        auto *CodePtr = ConstRow->getOperand(0);
        StringRef CodeStr =
            cast<ConstantDataArray>(CodePtr->getOperand(0))->getAsString();
        CodeStr = CodeStr.rtrim('\0');

        // Get base type name
        auto *TypeNamePtr = ConstRow->getOperand(2);
        StringRef TypeNameStr =
            cast<ConstantDataArray>(TypeNamePtr->getOperand(0))->getAsString();
        TypeNameStr = TypeNameStr.rtrim('\0');

        // Get offset in cpu env
        auto *Offset = cast<ConstantInt>(ConstRow->getOperand(4));
        // Get size of variable in cpu env
        auto *SizeInBytes = cast<ConstantInt>(ConstRow->getOperand(5));
        unsigned SizeInBits = 8 * SizeInBytes->getLimitedValue();

        auto *Stride = cast<ConstantInt>(ConstRow->getOperand(6));
        auto *NumElements = cast<ConstantInt>(ConstRow->getOperand(7));

        if (auto It = TypeIndexMap.find(TypeNameStr);
            It == TypeIndexMap.end()) {
            TypeIndexMap[TypeNameStr] = ResultTcgGlobalMap.size();
            ResultTcgGlobalMap.emplace_back();
        }

        const size_t Index = TypeIndexMap[TypeNameStr];
        ResultTcgGlobalMap[Index][Offset->getLimitedValue()] = {
            CodeStr,
            SizeInBits,
            NumElements->getLimitedValue(),
            Stride->getLimitedValue(),
        };
    }

    return Mappings;
}
