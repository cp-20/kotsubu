#!/usr/bin/env bash
# Compare the definitions of file formats with other decoders, and with our results:
# run.sh [--list] [--shard PART/COUNT | NAME...]
set -euo pipefail
cd "$(dirname "$0")/../../.."
list=false
if [[ ${1:-} == --list ]]; then list=true; shift; fi
(( $# )) || set -- --shard 1/1
if [[ $1 == --shard ]]; then
    if [[ $# != 2 || ! $2 =~ ^([1-9][0-9]*)/([1-9][0-9]*)$ ]]; then
        echo "Expected --shard PART/COUNT" >&2
        exit 2
    fi
    part=${BASH_REMATCH[1]} count=${BASH_REMATCH[2]}
    (( part <= count )) || { echo "No such part: $2" >&2; exit 2; }
    tests=()
    index=0
    for file in native/test/readers/*.mjs; do
        [[ -f $file ]] || continue
        name=${file##*/}
        name=${name%.mjs}
        case $name in chromium | libjpeg | libwebp | lifelike | loss | programs | sources) continue ;; esac
        if (( index % count == part - 1 )); then tests+=("$name"); fi
        (( ++index ))
    done
    (( ${#tests[@]} )) || { echo "No format tests in part $2" >&2; exit 2; }
    set -- "${tests[@]}"
fi
if $list; then printf '%s\n' "$@"; exit; fi
if (( $# > 1 )); then
    bash scripts/each.sh native/test/readers/run.sh "$@"
    exit
fi
name=$1
echo "== $name"
export BUILD_DIR=${BUILD_DIR:-$PWD/build/native}
bash native/test/references.sh
(cd native/proofs && lake build show judge)
# A library with all settings of its encoder, for LIBRARY.mjs
library() { # LIBRARY -lNAME...
    local prefix=$BUILD_DIR/prefix
    mkdir -p build/readers
    emcc -O2 -Wall -Wextra -Werror -I"$prefix/include" "native/test/readers/$1.c" "${@:2}" -L"$prefix/lib" -sALLOW_MEMORY_GROWTH=1 -sMODULARIZE=1 \
        -sEXPORT_ES6=1 -sENVIRONMENT=node -sEXPORTED_FUNCTIONS=_malloc,_free -sEXPORTED_RUNTIME_METHODS=HEAPU8,HEAP16,HEAP32,UTF8ToString -o "build/readers/$1.mjs"
}
if [ "$name" = judge ]; then
    mkdir -p build/readers/judge
    emcc -std=gnu11 -O2 -Wall -Wextra -Werror -msimd128 -mrelaxed-simd \
        native/test/readers/judge{,-photo}.c native/{areas,exif,jpeg-data,jpeg-wide,lanczos,output,planes,resize,strips}.c \
        -sALLOW_MEMORY_GROWTH=1 -sMODULARIZE=1 -sEXPORT_ES6=1 -sENVIRONMENT=node -sEXPORTED_FUNCTIONS=_malloc,_free \
        -sEXPORTED_RUNTIME_METHODS=HEAPU8,HEAP32 --emit-symbol-map -o build/readers/judge/parts.mjs
    # Our code has to calculate the same here as in the package.
    "$(dirname "$(readlink -f "$(command -v emcc)")")/../bin/wasm-dis" build/readers/judge/parts.wasm -o build/readers/judge/parts.wat
    node native/test/relaxed.mjs build/readers/judge/parts.wat build/readers/judge/parts.mjs.symbols
fi
if [ "$name" = refusals ]; then
    REFUSE=1 OUT_DIR=build/readers/refusals bash native/compact.sh
fi
if [ "$name" = states ]; then
    bash test/properties/states.sh
fi
if [ "$name" = lzw ] || [ "$name" = gif ] || [ "$name" = vp8-levels ]; then
    mkdir -p build/readers
    emcc -std=gnu11 -O2 -Wall -Wextra -Werror -Wno-unused-function -msimd128 -mrelaxed-simd -Inative -Inative/test "native/test/readers/$name.c" \
        -sNODERAWFS=1 -sEXIT_RUNTIME=1 -sALLOW_MEMORY_GROWTH=1 -o "build/readers/$name.cjs"
fi
if [ "$name" = srgb ]; then
    mkdir -p build/readers
    emcc -std=gnu11 -O2 -Wall -Wextra -Werror -msimd128 -mrelaxed-simd native/profile.c --no-entry \
        -sMODULARIZE=1 -sEXPORT_ES6=1 -sENVIRONMENT=node -sEXPORTED_FUNCTIONS=_profile_is_srgb,_malloc,_free \
        -sEXPORTED_RUNTIME_METHODS=HEAPU8 -o build/readers/srgb.mjs
fi
if [ "$name" = jpeg-limits ]; then
    mkdir -p build/readers
    emcc -std=gnu11 -O2 -Wall -Wextra -Werror -Wno-unused-function -msimd128 -mrelaxed-simd -Inative native/test/readers/jpeg-limits.c native/output.c \
        -sEXIT_RUNTIME=1 -sALLOW_MEMORY_GROWTH=1 -o build/readers/jpeg-limits.cjs
fi
if [ "$name" = squares ]; then
    mkdir -p build/readers
    emcc -std=gnu11 -O2 -Wall -Wextra -Werror -Wno-unused-function -msimd128 -mrelaxed-simd -Inative -Inative/test native/test/readers/squares.c \
        native/{planes,lanczos,jpeg-data,jpeg-wide,exif}.c \
        -sNODERAWFS=1 -sEXIT_RUNTIME=1 -sALLOW_MEMORY_GROWTH=1 -o build/readers/squares.cjs
fi
if [ "$name" = deflate ]; then
    mkdir -p build/readers
    emcc -std=gnu11 -O2 -Wall -Wextra -Werror -msimd128 -mrelaxed-simd -Inative -Inative/test native/test/readers/deflate.c \
        -sNODERAWFS=1 -sEXIT_RUNTIME=1 -sALLOW_MEMORY_GROWTH=1 -o build/readers/deflate.cjs
fi
case $name in
    # With its own reader for containers. sharp uses the reader of the demuxer.
    webp | vp8) library libwebp -lwebp -lsharpyuv ;;
    jpeg | sizes) library libjpeg -ljpeg ;;
esac
node "native/test/readers/$name.mjs"
