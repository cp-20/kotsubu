#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
root=${AVIF_BUILD_DIR:-${BUILD_DIR:-$here/build}/avif}
out=${OUT_DIR:-$here/dist-complete}
prefix="$root/prefix"
mkdir -p "$out"
export EMCC_CORES=1 BINARYEN_CORES=1
emcc -Oz -DNDEBUG -flto -msimd128 -I"$prefix/include" -L"$prefix/lib" \
    "$here/complete/avif.c" -lavif -laom --no-entry \
    -sMODULARIZE=1 -sEXPORT_ES6=1 -sENVIRONMENT=web -sDYNAMIC_EXECUTION=0 \
    -sFILESYSTEM=0 -sALLOW_MEMORY_GROWTH=1 -sINITIAL_MEMORY=8388608 \
    -sMAXIMUM_MEMORY=67108864 -sSTACK_SIZE=2097152 -sABORTING_MALLOC=0 \
    -sMALLOC=emmalloc -sEXPORTED_FUNCTIONS=_malloc,_free \
    -sEXPORTED_RUNTIME_METHODS=HEAPU8,HEAPU32 \
    -sINCOMING_MODULE_JS_API=instantiateWasm,printErr,print -o "$out/avif.mjs"
wc -c "$out"/avif.{wasm,mjs}
