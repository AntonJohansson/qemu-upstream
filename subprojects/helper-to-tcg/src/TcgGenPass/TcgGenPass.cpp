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

#include "TcgGenPass.hpp"
#include "CmdLineCategories.hpp"
#include "Error.hpp"
#include "HelperName.hpp"
#include "LinearizeBlocks.hpp"
#include "LlvmCompat.hpp"
#include "MapAnnotationAnalysis.hpp"
#include "MapDebugInfoAnalysis.hpp"
#include "MapTcgGlobalAnalysis.hpp"
#include "StringBuilder.hpp"
#include "TcgEmit.hpp"
#include "TcgType.hpp"
#include "ValueMapping.hpp"
#include "llvm/Support/FileSystem.h"

#include <llvm/ADT/PostOrderIterator.h>
#include <llvm/ADT/SmallBitVector.h>
#include <llvm/ADT/StringRef.h>
#include <llvm/ADT/StringSet.h>
#include <llvm/Analysis/CallGraph.h>
#include <llvm/IR/BasicBlock.h>
#include <llvm/IR/Constants.h>
#include <llvm/IR/DerivedTypes.h>
#include <llvm/IR/Function.h>
#include <llvm/IR/Module.h>
#include <llvm/Support/Debug.h>
#include <llvm/Support/FormatVariadic.h>
#include <llvm/Support/ToolOutputFile.h>
#include <llvm/Support/raw_ostream.h>

#define DEBUG_TYPE "tcg-gen-pass"

using namespace llvm;

static cl::opt<std::string>
    OutputSourceFilename("output-source", cl::desc("output .c file."),
                         cl::init("helper-to-tcg-emitted.c"),
                         cl::cat(CatPipeline));

static cl::opt<std::string>
    OutputHeaderFilename("output-header", cl::desc("output .h file."),
                         cl::init("helper-to-tcg-emitted.h"),
                         cl::cat(CatPipeline));

static cl::opt<std::string> OutputHelpersFilename(
    "output-helpers", cl::desc("output support helper.h file."),
    cl::init("helper-to-tcg-support-helpers.h"), cl::cat(CatPipeline));

static cl::opt<std::string> OutputEnabledFilename(
    "output-enabled", cl::desc("output list of tranlated functions."),
    cl::init("helper-to-tcg-enabled"), cl::cat(CatPipeline));

static cl::opt<std::string> OutputManualFilename(
    "output-manual-call",
    cl::desc(
        "output list of tranlated functions that need to be called manually."),
    cl::init("helper-to-tcg-manual"), cl::cat(CatPipeline));

static cl::opt<bool>
    ErrorOnTranslationFailure("error-on-translation-failure",
                              cl::desc("Abort translation on first failure."),
                              cl::init(false), cl::cat(CatPipeline));

static cl::opt<bool>
    SilentErrors("silent-errors",
                 cl::desc("Don't log failed translations to stderr"),
                 cl::init(false), cl::cat(CatVector));

static cl::opt<uint32_t> MaxVectorTempBytes(
    "max-vector-temp-bytes",
    cl::desc("Maximum bytes to be allocated for vector temporaries"),
    cl::init(0), cl::cat(CatVector));

static cl::opt<uint32_t> MaxVectorInstructions(
    "max-vector-instructions",
    cl::desc(
        "Maximum number of vector instructions an emitted function may have"),
    cl::init(0), cl::cat(CatVector));

// Strings are owned by the module-level `StringBuilder`.
struct TranslatedFunction {
    StringRef Name;
    StringRef Decl;
    StringRef Code;
    StringRef DispatchCode;
    bool IsHelper = false;
    bool IsVectorInstruction = false;
    bool NeedDisasContext = false;
    bool HasVectorTemporaries = false;
    bool NeedVectorSizeChangeOps = false;
};

static Expected<TranslatedFunction>
translateFunction(Module &M, FunctionAnalysisManager &FAM, Function *F,
                  const TcgGlobalMapTy &TcgGlobals,
                  const AnnotationMapTy &Annotations,
                  const DebugInfoMapTy &DebugInfo,
                  const SmallPtrSet<Function *, 16> &HasTranslatedFunction,
                  StringBuilder &Scratch, StringBuilder &Output) {
    assert(!F->isDeclaration());

    TranslatedFunction TF = {
        .Name = F->getName(),
    };

    {
        // Remove prefix for helper functions to get cleaner emitted names
        TF.IsHelper = consumeHelperPrefix(TF.Name);
    }

    // `Scratch` owns all function-local strings (`TcgV` names, constant
    // expressions, ...) and is reset between functions.
    SmallString<4096> Body;
    raw_svector_ostream Out(Body);
    CEmitter CE(Scratch);
    TcgEmitter TE(Out, CE, Scratch);
    TempAllocationData TAD;

    // Following block of function calls make up the majority of the backend,
    // the rest is mostly string emission.
    {
        // Linearize blocks, putting into a vector and breaking the LLVM IR by
        // some replacing branches with pseudo instructions.
        const LinearBlocks Blocks = linearizeAndOptimizeBlocks(*F);
        LLVM_DEBUG({
            dbgs() << "Translating " << F->getName() << "\n";
            for (auto &BB : Blocks) {
                dbgs() << *BB << "\n";
            }
        });

        // Map arguments to `TcgV`, store results in `TempAllocationData`.
        if (auto Err = mapArguments(*F, Annotations, DebugInfo, TAD); Err) {
            return Err;
        }

        // Make a forward pass over the IR, and propagate constant expressions
        // forward, assigning them to values in `TempAllocationData`.
        if (auto Err = propagateConstantExpressions(CE, *F, Blocks, Annotations,
                                                    DebugInfo, TcgGlobals, TAD);
            Err) {
            return Err;
        }

        // Make a backward pass over the IR and assign temporary `TcgV`s to
        // non-constant expressions, attempt to reuse created temporaries.
        // Mapped temporaries are stored in `TempAllocationData`.
        if (auto Err = allocateTemporaries(*F, Blocks, Annotations, DebugInfo,
                                           CE, TcgGlobals, TAD);
            Err) {
            return Err;
        }

        // At this point all `Value`s in the function have been mapped to either
        // a temporary or a constant expression, with the exception of labels.
        // Make a forward pass over the IR and emit the final TCG operations.
        if (auto Err = mapTcgOperations(Blocks, TcgGlobals, Annotations,
                                        HasTranslatedFunction, TAD, TE, CE);
            Err) {
            return Err;
        }
    }

    SmallVector<TcgV, 4> CArgs;
    if (!F->getReturnType()->isVoidTy()) {
        assert(TAD.hasReturnValue());
        TF.IsVectorInstruction = (TAD.ReturnValue.Kind == IrPtrToVector);
        CArgs.push_back(TAD.ReturnValue);
    }
    for (const Argument &Arg : F->args()) {
        TcgV T = TAD.Map[&Arg];
        TF.IsVectorInstruction |= (T.Kind == IrPtrToVector);
        CArgs.push_back(T);
    }

    StringRef GenHelperCall =
        translatedHelperCall(TE, CE, Output, TF.Name, CArgs);
    StringRef Declaration =
        translatedDeclaration(TE, Output, TF.Name, CArgs, TE.NeedDisasContext);
    StringRef Definition = translatedDefinition(Output, F, Declaration, Body);

    TF.DispatchCode = GenHelperCall;
    TF.Decl = Declaration;
    TF.Code = Definition;

    if (MaxVectorTempBytes > 0 and
        TE.allocatedVectorMemory() > MaxVectorTempBytes) {
        return mkError(formatv("Uses too much vector memory: {0} > {1}",
                               TE.allocatedVectorMemory(), MaxVectorTempBytes)
                           .str());
    }

    if (MaxVectorInstructions > 0 and
        TE.numVectorInstructions() > MaxVectorInstructions) {
        return mkError(formatv("Uses too many vector instructions: {0} > {1}",
                               TE.numVectorInstructions(),
                               MaxVectorInstructions)
                           .str());
    }

    TF.HasVectorTemporaries = (TE.allocatedVectorMemory() > 0);
    TF.NeedVectorSizeChangeOps = TE.NeedVectorSizeChangeOps;
    TF.NeedDisasContext |= TE.NeedDisasContext;

    return TF;
}

PreservedAnalyses TcgGenPass::run(Module &M, ModuleAnalysisManager &MAM) {
    const auto &Annotations =
        MAM.getResult<MapAnnotationAnalysis>(M).Annotations;
    const auto &DebugInfo = MAM.getResult<MapDebugInfoAnalysis>(M);
    const auto &TcgGlobals = MAM.getResult<MapTcgGlobalAnalysis>(M).Globals;
    auto &CG = MAM.getResult<CallGraphAnalysis>(M);
    auto &FAM =
        MAM.getResult<FunctionAnalysisManagerModuleProxy>(M).getManager();

    // Open files
    std::error_code EC;
    auto OF = sys::fs::OF_TextWithCRLF;
    ToolOutputFile OutSourceFile(OutputSourceFilename, EC, OF);
    ToolOutputFile OutHeaderFile(OutputHeaderFilename, EC, OF);
    ToolOutputFile OutHelpersFile(OutputHelpersFilename, EC, OF);
    ToolOutputFile OutEnabledFile(OutputEnabledFilename, EC, OF);
    ToolOutputFile OutManualFile(OutputManualFilename, EC, OF);
    if (EC) {
        compat::reportFatalUsageError(mkError("Failed to open output files"));
    }
    raw_ostream &OutSource = OutSourceFile.os();
    raw_ostream &OutHeader = OutHeaderFile.os();
    raw_ostream &OutHelpers = OutHelpersFile.os();
    raw_ostream &OutEnabled = OutEnabledFile.os();
    raw_ostream &OutManual = OutManualFile.os();

    // Vector of translation results, order matters, lower indices are emitted
    // higher up in the output file, and may be used by the higher indices.
    SmallVector<TranslatedFunction, 16> TranslatedFunctions;
    // Two sets used for quickly looking up whether or not a function has
    // already been translated, or the translation failed.
    SmallPtrSet<Function *, 16> FailedToTranslateFunction;
    SmallPtrSet<Function *, 16> HasTranslatedFunction;
    bool NeedVectorMem = false;
    bool NeedVectorSizeChangeOps = false;
    bool NeedDisasContext = false;
    // `Output` owns the emitted code of all translated functions, `Scratch`
    // owns function-local strings and is reset between functions.
    StringBuilder Output;
    StringBuilder Scratch;
    for (Function &F : M) {
        if (F.isDeclaration()) {
            continue;
        }

        // Depth first traversal of call graph.  Needed to ensure called
        // functions are translated before the current function.
        CallGraphNode *Node = CG[&F];
        for (auto *N : post_order(Node)) {
            Function *F = N->getFunction();

            // If F in the call graph has already been translated and failed,
            // abort translation of the current function.
            if (FailedToTranslateFunction.contains(F)) {
                break;
            }

            // Skip translation of invalid functions or functions that have
            // already been translated.
            if (!F or F->isDeclaration() or HasTranslatedFunction.contains(F)) {
                continue;
            }

            // Reset variable IDs for the current function, since al TcgVs are
            // function-local.
            TcgV::resetId();
            Scratch.reset();

            auto Translated =
                translateFunction(M, FAM, F, TcgGlobals, Annotations, DebugInfo,
                                  HasTranslatedFunction, Scratch, Output);
            if (!Translated) {
                FailedToTranslateFunction.insert(F);
                if (!SilentErrors) {
                    errs() << "Failed to translate " << F->getName() << ": "
                           << Translated.takeError() << "\n";
                }
                if (ErrorOnTranslationFailure) {
                    return PreservedAnalyses::all();
                }
            } else {
                TranslatedFunctions.push_back(*Translated);
                HasTranslatedFunction.insert(F);
                NeedVectorMem |= Translated->HasVectorTemporaries;
                NeedVectorSizeChangeOps |= Translated->NeedVectorSizeChangeOps;
                NeedDisasContext |= Translated->NeedDisasContext;
            }
        }
    }

    // Preamble
    OutSource << "#include \"qemu/osdep.h\"\n";
    OutSource << "#include \"qemu/log.h\"\n";
    OutSource << "#include \"cpu.h\"\n";
    OutSource << "#include \"translate.h\"\n";
    OutSource << "#include \"tcg/tcg-op.h\"\n";
    OutSource << "#include \"tcg/tcg-op-gvec.h\"\n";
    OutSource << "#include \"tcg/tcg.h\"\n";
    // OutSource << "#include \"exec/helper-gen.h\"\n";
    if (NeedDisasContext) {
        OutSource << "#include \"translate.h\"\n";
    }
    OutSource << "#include \"tcg/tcg-global-mappings.h\"\n";
    // if (MmuIndexFunction.size() > 0) {
    //     OutSource << "#include \"exec/translation-block.h\"";
    // }
    OutSource << '\n';

    StringRef HeaderPath = OutputHeaderFilename;
    HeaderPath = HeaderPath.substr(HeaderPath.find_last_of('/') + 1);
    OutSource << "#include \"" << HeaderPath << "\"\n";
    OutSource << '\n';
    // Emit extern definitions for all global TCGv_* that are mapped
    // to the CPUState.
    for (size_t TypeIndex = 0; TypeIndex < TcgGlobals.size(); ++TypeIndex) {
        for (auto &P : TcgGlobals[TypeIndex]) {
            const TcgGlobal &Global = P.second;
            auto Size = ValueSize::fromBitWidth(Global.Size);
            assert(Size);
            OutSource << "extern " << "TCGv_i" << (int)Size->TcgBitWidth << " "
                      << Global.Code;
            if (Global.NumElements > 1) {
                OutSource << "[" << Global.NumElements << "]";
            }
            OutSource << ";\n";
        }
    }

    if (NeedVectorSizeChangeOps) {
        emitVectorSizeChangeOps(OutSource, OutHelpers, VL);
    }

    if (NeedVectorMem) {
        emitVectorMem(OutSource);
    }

    if (NeedDisasContext) {
        OutHeader << "struct DisasContext;\n";
        OutHeader << "typedef struct DisasContext DisasContext;\n";
        OutSource << "#include \"translate.h\"\n";
    }

    // Emit translated functions
    for (auto &TF : TranslatedFunctions) {
        OutSource << TF.Code << '\n';
        OutHeader << TF.Decl << '\n';
        OutEnabled << TF.Name << '\n';
        if (TF.NeedDisasContext) {
            OutManual << TF.Name << '\n';
        }
    }

    OutHeader << "#include \"tcg/helper-info.h\"\n";
    OutHeader << "#include \"exec/helper-head.h.inc\"\n";
    for (Function &F : M) {
        StringRef Name = F.getName();
        if (!consumeHelperPrefix(Name)) {
            continue;
        }
        if (!HasTranslatedFunction.contains(&F)) {
            SmallVector<Type *> ArgTys;
            for (auto &A : F.args()) {
                ArgTys.push_back(A.getType());
            }
            emitHelperGen(OutHeader, Name, F.getReturnType(), ArgTys);
        }
    }
    for (TranslatedFunction &TF : TranslatedFunctions) {
        if (!TF.NeedDisasContext) {
            OutHeader << TF.DispatchCode;
        }
    }

    OutSourceFile.keep();
    OutHeaderFile.keep();
    OutHelpersFile.keep();
    OutEnabledFile.keep();
    OutManualFile.keep();

    return PreservedAnalyses::all();
}
