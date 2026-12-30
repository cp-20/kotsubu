#!/usr/bin/env bash
# Three modules for AVIF: our writer, our reader, and the libraries. A Worker only contains those that it imports, and nothing uses
# the libraries any more.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
root=${AVIF_BUILD_DIR:-${BUILD_DIR:-$here/build}/avif}
out=${OUT_DIR:-$here/dist-complete}
prefix="$root/prefix"
mkdir -p "$out"
export EMCC_CORES=1 BINARYEN_CORES=1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# link NAME FLAGS...: a module from objects, with the memory of memory.c
link() {
    local name=$1
    shift
    emcc -O3 -DNDEBUG -flto -msimd128 "$tmp"/{memory,grow}.o "$@" --no-entry -Wl,--wrap=emscripten_resize_heap \
        -sBINARYEN_EXTRA_PASSES=--one-caller-inline-max-function-size=30 -sSTANDALONE_WASM -sFILESYSTEM=0 -sALLOW_MEMORY_GROWTH=1 \
        -sMAXIMUM_MEMORY=67108864 -sABORTING_MALLOC=0 -sMALLOC=emmalloc -sEXPORTED_FUNCTIONS=_malloc,_free \
        --emit-symbol-map -o "$out/$name.wasm"
    wc -c "$out/$name.wasm"
}

for file in memory grow; do
    emcc -Oz -DNDEBUG -flto -msimd128 -c "$here/$file.c" -o "$tmp/$file.o"
done

# Without -flto here, only our files get relaxed SIMD instructions, and nothing of the libraries for C: there, the results
# would depend on the CPU.
declare -A files=(
    [avif-write]='av1/encoder av1/encoder-angles avif-writer complete/avif-moving complete/avif-still output'
    [avif-read]='areas av1/coefficients av1/decoder av1/headers av1/later-modes av1/later-vectors av1/modes av1/motion av1/movie av1/noise
        av1/transforms av1/transforms-wide
        avif-cell avif-colors avif-file avif-fit avif-reader complete/avif-read lanczos marks resize shrink strips'
)
# The files where time is spent. The loops that need to be unrolled say so. All others would only make the modules larger.
# The rest takes hardly any time: headers, boxes, and what only few pictures need, such as film grain.
level() {
    case $1 in
    av1/coefficients | av1/decoder | av1/later-* | av1/transforms | avif-colors) echo -O3 ;;
    av1/encoder* | av1/modes) echo -Os ;;
    *) echo -Oz ;;
    esac
}
for name in "${!files[@]}"; do
    objects=()
    for file in ${files[$name]}; do
        objects+=("$tmp/$(basename "$file").o")
        emcc "$(level "$file")" -fno-unroll-loops -fno-vectorize -fno-slp-vectorize -DNDEBUG -msimd128 -mrelaxed-simd \
            -Werror=macro-redefined -c "$here/$file.c" -o "${objects[-1]}"
    done
    link "$name" "${objects[@]}" -mrelaxed-simd -sINITIAL_MEMORY=4194304 -sSTACK_SIZE=524288
    "$(dirname "$(readlink -f "$(command -v emcc)")")/../bin/wasm-dis" "$out/$name.wasm" -o "$tmp/$name.wat"
    node "$here/test/relaxed.mjs" "$tmp/$name.wat" "$out/$name.wasm.symbols"
done

# Free the encoder of the library before the file is written. Read the display matrix of sequences and resize alpha planes that
# have dimensions of their own.
cp "$root"/avif/src/{codec_aom,read}.c "$tmp/"
patch -s -f -F 0 "$tmp/codec_aom.c" < "$here/complete/avif-memory.patch"
patch -s -f -F 0 "$tmp/read.c" < "$here/complete/avif-alpha.patch"
patch -s -f -F 0 "$tmp/read.c" < "$here/complete/avif-track.patch"
libraries=()
for file in "$here"/complete/{outside,avif}.c "$tmp"/{codec_aom,read}.c; do
    libraries+=("$tmp/$(basename "$file" .c)-library.o")
    emcc -Oz -DNDEBUG -flto -msimd128 -I"$prefix/include" -I"$root/avif/include" \
        -DAVIF_CODEC_AOM=1 -DAVIF_CODEC_AOM_DECODE=1 -DAVIF_CODEC_AOM_ENCODE=1 -c "$file" -o "${libraries[-1]}"
done
link avif-library "${libraries[@]}" -L"$prefix/lib" -lavif -laom -sINITIAL_MEMORY=8388608 -sSTACK_SIZE=2097152
