#include "ValueMapping.hpp"

#include "Error.h"
#include "FunctionAnnotation.h"
#include "backend/TcgType.h"

#include <llvm/IR/Constants.h>
#include <llvm/IR/DerivedTypes.h>
#include <llvm/IR/Function.h>
#include <llvm/IR/Module.h>

#define DEBUG_TYPE "map-arguments"

using namespace llvm;

static Expected<TcgV> mapIntegerArgument(TempAllocationData &TAD,
                                         const DebugInfoMapTy &DebugInfo,
                                         const Argument *Arg,
                                         uint8_t Annotations) {
    auto *IntTy = cast<IntegerType>(Arg->getType());
    const uint32_t LlvmSize = IntTy->getBitWidth();
    if (LlvmSize > 64) {
        return mkError("Bit widths > 64 are not supported: ", Arg);
    }

    // If the value has an associated name from the debug information, use it
    StringRef Name{};
    if (auto It = DebugInfo.find(Arg); It != DebugInfo.end()) {
        Name = It->second.VarName;
    }

    const uint32_t TcgSize = llvmToTcgSize(LlvmSize);
    if ((Annotations & (uint8_t)ArgumentAnnotation::Immediate) != 0) {
        auto Tcg = TcgV::makeImmediate(Name, TcgSize, LlvmSize);
        return TAD.map(Arg, Tcg);
    } else {
        auto Tcg = TcgV::makeTemp(TcgSize, LlvmSize, IrValue);
        Tcg.Name = Name;
        Tcg.HasName = !Name.empty();
        return TAD.map(Arg, Tcg);
    }
}

static Expected<TcgV> mapPointerArgument(TempAllocationData &TAD,
                                         const DebugInfoMapTy &DebugInfo,
                                         const Argument *Arg,
                                         uint8_t Annotations) {
    // If the value has an associated name from the debug information, use it
    StringRef Name{};
    if (auto It = DebugInfo.find(Arg); It != DebugInfo.end()) {
        Name = It->second.VarName;
    }

    if ((Annotations & (uint8_t)ArgumentAnnotation::PtrToOffset) != 0) {
        auto Tcg = TcgV::makeVector(GuestPtrSize, GuestPtrSize, 1);
        Tcg.Name = Name;
        Tcg.HasName = !Name.empty();
        return TAD.map(Arg, Tcg);
    } else {
        auto Tcg = TcgV::makeTemp(GuestPtrSize, GuestPtrSize, IrPtr);
        Tcg.Name = Name;
        Tcg.HasName = !Name.empty();
        return TAD.map(Arg, Tcg);
    }
}

static Expected<TcgV> mapArgument(TempAllocationData &Data,
                                  const DebugInfoMapTy &DebugInfo,
                                  const Argument *Arg, uint8_t Annotations) {
    // We only map each argument once, assert it's not been mapped previously.
    assert(!Data.Map.count(Arg));

    Type *Ty = Arg->getType();
    if (isa<IntegerType>(Ty)) {
        return mapIntegerArgument(Data, DebugInfo, Arg, Annotations);
    } else if (isa<PointerType>(Ty)) {
        return mapPointerArgument(Data, DebugInfo, Arg, Annotations);
    }

    return mkError("Unable to map value ", Arg);
}

Error mapArguments(const llvm::Function &F,
                   const AnnotationMapTy &AnnotationMap,
                   const DebugInfoMapTy &DebugInfo, TempAllocationData &Data) {
    // Map arguments
    for (size_t I = 0; I < F.arg_size(); ++I) {
        const Argument *Arg = F.getArg(I);
        auto It = AnnotationMap.find(&F);
        const uint8_t Annotations =
            (It != AnnotationMap.end()) ? It->second.getArgFlag(I) : 0;
        Expected<TcgV> TcgArg = mapArgument(Data, DebugInfo, Arg, Annotations);
        if (!TcgArg) {
            return TcgArg.takeError();
        }
        LLVM_DEBUG({
            dbgs() << "Mapped argument " << *Arg << " to: \n";
            TcgArg->dump(dbgs());
        });
    }

    return Error::success();
}
