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
# Our own encoder has to be fast. The libraries are small instead. Without -flto here, only our files get relaxed SIMD
# instructions. In the libraries, their results would depend on the CPU.
ours=()
for file in av1/{coefficients,decoder,encoder,headers,modes,motion,noise,transforms} areas avif-{colors,file,reader,writer} lanczos marks output resize shrink strips complete/avif-{read,still}; do
    ours+=("$tmp/our-$(basename "$file").o")
    emcc -O3 -DNDEBUG -msimd128 -mrelaxed-simd -Werror=macro-redefined -c "$here/$file.c" -o "${ours[-1]}"
done
for file in "$here"/{memory,grow,complete/{outside,avif}}.c "$tmp"/{codec_aom,read}.c; do
    emcc -Oz -DNDEBUG -flto -msimd128 -I"$prefix/include" -I"$root/avif/include" \
        -DAVIF_CODEC_AOM=1 -DAVIF_CODEC_AOM_DECODE=1 -DAVIF_CODEC_AOM_ENCODE=1 -c "$file" -o "$tmp/$(basename "$file" .c).o"
done
emcc -O3 -DNDEBUG -flto -msimd128 -L"$prefix/lib" \
    "${ours[@]}" "$tmp"/{memory,grow,outside,avif,codec_aom,read}.o -lavif -laom --no-entry \
    -Wl,--wrap=emscripten_resize_heap \
    -sBINARYEN_EXTRA_PASSES=--one-caller-inline-max-function-size=30 -sSTANDALONE_WASM -sFILESYSTEM=0 -sALLOW_MEMORY_GROWTH=1 -sINITIAL_MEMORY=8388608 \
    -sMAXIMUM_MEMORY=67108864 -sSTACK_SIZE=2097152 -sABORTING_MALLOC=0 \
    -sMALLOC=emmalloc -sEXPORTED_FUNCTIONS=_malloc,_free --emit-symbol-map -o "$out/avif.wasm"
"$(dirname "$(readlink -f "$(command -v emcc)")")/../bin/wasm-dis" "$out/avif.wasm" -o "$tmp/avif.wat"
node "$here/test/relaxed.mjs" "$tmp/avif.wat" "$out/avif.wasm.symbols"
wc -c "$out/avif.wasm"
