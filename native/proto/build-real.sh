#!/usr/bin/env bash
# build-real.sh NAME...: the encoders in native/vp8NAME as build/proto/NAME.mjs
set -euo pipefail
cd "$(dirname "$0")/.."; mkdir -p ../build/proto
for name in "$@"; do
    k=; ! grep -q chroma_mean "vp8$name/encoder.h" || k=-DKNOBS
    ! grep -q "int side)" "vp8$name/encoder.h" || k="$k -DSIDE"
    rm -f "../build/proto/$name".*
    EMCC_CORES=1 BINARYEN_CORES=1 emcc -O3 -flto ${NAMES:+--profiling-funcs} -DNDEBUG -msimd128 -mrelaxed-simd -ffp-contract=off -Wno-macro-redefined -sBINARYEN_EXTRA_PASSES=--one-caller-inline-max-function-size=30 $k -DENCODER="\"../vp8$name/encoder.c\"" \
        proto/bench-real.c output.c unseen.c -sENVIRONMENT=node -sMODULARIZE=1 -sEXPORT_ES6=1 -sALLOW_MEMORY_GROWTH=1 -sSTACK_SIZE=524288 -sINITIAL_MEMORY=33554432 \
        -sEXPORTED_FUNCTIONS=_malloc,_free -sEXPORTED_RUNTIME_METHODS=HEAPU8,HEAPF32,HEAP32 --no-entry -o "../build/proto/$name.mjs"
done
