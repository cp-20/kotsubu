#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
root=${HEIC_BUILD_DIR:-${BUILD_DIR:-$here/build}/heic}
out=${OUT_DIR:-$here/dist-complete}
prefix="$root/prefix"
mkdir -p "$out"
export EMCC_CORES=1 BINARYEN_CORES=1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
emcc -Oz -DNDEBUG -flto -c "$here/memory.c" -o "$tmp/memory.o"
em++ -Oz -std=c++17 -DNDEBUG -flto -fwasm-exceptions -I"$prefix/include" -L"$prefix/lib" \
    "$here/complete/heic.cpp" "$tmp/memory.o" -lheif -lde265 --no-entry \
    -Wl,--wrap=emscripten_resize_heap \
    -sMODULARIZE=1 -sEXPORT_ES6=1 -sENVIRONMENT=web -sDYNAMIC_EXECUTION=0 \
    -sFILESYSTEM=0 -sALLOW_MEMORY_GROWTH=1 -sINITIAL_MEMORY=4194304 \
    -sMAXIMUM_MEMORY=50331648 -sSTACK_SIZE=1048576 -sABORTING_MALLOC=0 \
    -sMALLOC=emmalloc -sEXPORTED_FUNCTIONS=_malloc,_free \
    -sEXPORTED_RUNTIME_METHODS=HEAPU8,HEAPU32 \
    -sINCOMING_MODULE_JS_API=instantiateWasm,printErr,print -o "$out/heic.mjs"
wc -c "$out"/heic.{wasm,mjs}
