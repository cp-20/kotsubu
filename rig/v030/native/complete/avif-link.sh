#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
root=${AVIF_BUILD_DIR:-${BUILD_DIR:-$here/build}/avif}
out=${OUT_DIR:-$here/dist-complete}
prefix="$root/prefix"
mkdir -p "$out"
export EMCC_CORES=1 BINARYEN_CORES=1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
# Encode single pictures with the settings for a single key frame, and free
# the encoder before the file is written. Read the display matrix of sequences
# and resize alpha planes that have dimensions of their own.
cp "$root"/avif/src/{codec_aom,read}.c "$tmp/"
patch -s -f -F 0 "$tmp/codec_aom.c" < "$here/complete/avif-memory.patch"
patch -s -f -F 0 "$tmp/read.c" < "$here/complete/avif-alpha.patch"
patch -s -f -F 0 "$tmp/read.c" < "$here/complete/avif-track.patch"
emcc -Oz -DNDEBUG -flto -msimd128 -I"$prefix/include" -L"$prefix/lib" \
    -I"$root/avif/include" -DAVIF_CODEC_AOM=1 -DAVIF_CODEC_AOM_DECODE=1 -DAVIF_CODEC_AOM_ENCODE=1 \
    "$here"/{memory,complete/avif}.c "$tmp"/{codec_aom,read}.c -lavif -laom --no-entry \
    -Wl,--wrap=emscripten_resize_heap \
    -sMODULARIZE=1 -sEXPORT_ES6=1 -sENVIRONMENT=web -sDYNAMIC_EXECUTION=0 \
    -sFILESYSTEM=0 -sALLOW_MEMORY_GROWTH=1 -sINITIAL_MEMORY=8388608 \
    -sMAXIMUM_MEMORY=67108864 -sSTACK_SIZE=2097152 -sABORTING_MALLOC=0 \
    -sMALLOC=emmalloc -sEXPORTED_FUNCTIONS=_malloc,_free \
    -sEXPORTED_RUNTIME_METHODS=HEAPU8,HEAPU32 \
    -sINCOMING_MODULE_JS_API=instantiateWasm,printErr,print -o "$out/avif.mjs"
wc -c "$out"/avif.{wasm,mjs}
