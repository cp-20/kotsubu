#!/usr/bin/env bash
# Three modules: our writer and our reader for AVIF, and the same reader for HEIC. A Worker only contains those that it imports.
# MODULES has the names of those to link. With RELAXED=0, they have no relaxed SIMD instructions, as in ../compact.sh.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
out=${OUT_DIR:-$here/dist-complete}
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

# Without -flto here, only our files get relaxed SIMD instructions, and nothing of the library for C: there, the results
# would depend on the CPU.
declare -A files=(
    [avif-write]='av1/encoder av1/encoder-angles av1/encoder-guesses avif-look avif-writer complete/avif-moving complete/avif-still look output'
    [avif-read]='areas av1/coefficients av1/decoder av1/headers av1/later-modes av1/later-vectors av1/modes av1/motion av1/movie av1/noise
        av1/transforms av1/transforms-wide
        avif-cell avif-colors avif-file avif-fit avif-reader complete/avif-read lanczos marks resize shrink strips'
    [heic]='areas hevc/decoder hevc/headers hevc/parse hevc/pixels-8 hevc/pixels-16 hevc/tables hevc/transforms
        heic-cell avif-colors avif-file avif-fit avif-reader complete/avif-read lanczos marks resize shrink strips'
)
# The files where time is spent. The loops that need to be unrolled say so. All others would only make the modules larger.
# The rest takes hardly any time: headers, boxes, and what only few pictures need, such as film grain.
level() {
    case $1 in
    av1/coefficients | av1/decoder | av1/later-* | av1/transforms | avif-colors | hevc/parse | hevc/pixels-8 | hevc/transforms) echo -O3 ;;
    av1/encoder* | av1/modes | look) echo -Os ;;
    *) echo -Oz ;;
    esac
}
relaxed=(-mrelaxed-simd)
[[ ${RELAXED:-1} == 1 ]] || relaxed=()
for name in ${MODULES:-"${!files[@]}"}; do
    objects=() kind=()
    [[ $name != heic ]] || kind=(-DHEIC)
    for file in ${files[$name]}; do
        objects+=("$tmp/$(basename "$file").o")
        emcc "$(level "$file")" -fno-unroll-loops -fno-vectorize -fno-slp-vectorize -DNDEBUG -msimd128 "${relaxed[@]}" "${kind[@]}" \
            -Werror=macro-redefined -c "$here/$file.c" -o "${objects[-1]}"
    done
    link "$name" "${objects[@]}" "${relaxed[@]}" -sINITIAL_MEMORY=4194304 -sSTACK_SIZE=524288
    "$(dirname "$(readlink -f "$(command -v emcc)")")/../bin/wasm-dis" "$out/$name.wasm" -o "$tmp/$name.wat"
    if [[ ${RELAXED:-1} == 1 ]]; then
        node "$here/test/relaxed.mjs" "$tmp/$name.wat" "$out/$name.wasm.symbols"
    elif grep -q "\.relaxed_" "$tmp/$name.wat"; then
        echo "There are still relaxed SIMD instructions." >&2
        exit 1
    fi
done
