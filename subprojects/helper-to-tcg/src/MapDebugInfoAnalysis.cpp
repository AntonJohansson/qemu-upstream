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

#include "MapDebugInfoAnalysis.hpp"

#include <llvm/ADT/StringSet.h>
#if LLVM_VERSION_MAJOR >= 19
#include <llvm/IR/DebugProgramInstruction.h>
#endif
#include <llvm/IR/IntrinsicInst.h>
#include <llvm/IR/Module.h>

using namespace llvm;

AnalysisKey MapDebugInfoAnalysis::Key;

static void collectDebugInfo(Function &F, DebugInfoMapTy &ResultDebugInfo) {
    StringSet EncounteredNames;
    for (auto &BB : F) {
        for (Instruction &I : BB) {
#if LLVM_VERSION_MAJOR >= 19
            for (DbgVariableRecord &DVR :
                 filterDbgVars(I.getDbgRecordRange())) {
                if (!DVR.isDbgValue()) {
                    continue;
                }
                StringRef BaseType{};
                StringRef VarName{};
                if (auto *Derived =
                        dyn_cast<DIDerivedType>(DVR.getVariable()->getType())) {
                    BaseType = Derived->getBaseType()->getName();
                }
                VarName = DVR.getVariable()->getName();
                if (ResultDebugInfo.find(DVR.getValue(0)) ==
                        ResultDebugInfo.end() and
                    !EncounteredNames.contains(VarName.data())) {
                    ResultDebugInfo[DVR.getValue(0)] = {VarName, BaseType};
                    EncounteredNames.insert(VarName.data());
                }
            }
#else
            if (I.isDebugOrPseudoInst()) {
                if (const auto *Dbg = dyn_cast<DbgValueInst>(&I)) {
                    StringRef BaseType{};
                    StringRef VarName{};
                    if (auto *Derived = dyn_cast<DIDerivedType>(
                            Dbg->getVariable()->getType())) {
                        BaseType = Derived->getBaseType()->getName();
                    }
                    VarName = Dbg->getVariable()->getName();
                    if (ResultDebugInfo.find(Dbg->getValue(0)) ==
                            ResultDebugInfo.end() and
                        !EncounteredNames.contains(VarName.data())) {
                        ResultDebugInfo[Dbg->getValue(0)] = {VarName, BaseType};
                        EncounteredNames.insert(VarName.data());
                    }
                }
            }
#endif
        }
    }
}

MapDebugInfoAnalysis::Result
MapDebugInfoAnalysis::run(Module &M, ModuleAnalysisManager &MAM) {
    Result DebugInfo;
    for (Function &F : M) {
        collectDebugInfo(F, DebugInfo);
    }
    return DebugInfo;
}
