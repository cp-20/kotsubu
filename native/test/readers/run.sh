#!/usr/bin/env bash
# Compare the definitions of file formats with other decoders, and with our results:
# run.sh [--shard PART/COUNT | NAME...]
set -euo pipefail
cd "$(dirname "$0")/../../.."
export BUILD_DIR=${BUILD_DIR:-$PWD/build/native}
bash native/test/references.sh
(cd native/proofs && lake build show judge)
# All of them, without the files that only have what they share
if [ $# -eq 0 ] || [ "$1" = --shard ]; then
    shard=${2:-1/1}
    set -- $(cd native/test/readers && ls *.mjs | grep -vE '^(chromium|libjpeg|libwebp|programs|sources)\.mjs$' | sed 's/\.mjs$//' | awk "NR % ${shard#*/} == ${shard%/*} % ${shard#*/}")
fi
# A library with all settings of its encoder, for LIBRARY.mjs
library() { # LIBRARY -lNAME...
    local prefix=$BUILD_DIR/prefix
    mkdir -p build/readers
    emcc -O2 -Wall -Wextra -Werror -I"$prefix/include" "native/test/readers/$1.c" "${@:2}" -L"$prefix/lib" -sALLOW_MEMORY_GROWTH=1 -sMODULARIZE=1 \
        -sEXPORT_ES6=1 -sENVIRONMENT=node -sEXPORTED_FUNCTIONS=_malloc,_free -sEXPORTED_RUNTIME_METHODS=HEAPU8,HEAP16,HEAP32,UTF8ToString -o "build/readers/$1.mjs"
}
for name in "$@"; do
    echo "== $name"
    if [ "$name" = judge ]; then
        mkdir -p build/readers/judge
        emcc -std=gnu11 -O2 -Wall -Wextra -Werror -msimd128 -mrelaxed-simd \
            native/test/readers/judge{,-gif,-jpeg,-photo,-video}.c native/{alpha-reader,areas,exif,gif-planes,gif-reader,jpeg-data,jpeg-wide,lanczos,marks,output,planes,resize,webp-file}.c \
            native/vp8l-{codes,colors,picture,predict,reader,symbols}.c native/vp8/{decoder,pixels}.c \
            -sALLOW_MEMORY_GROWTH=1 -sMODULARIZE=1 -sEXPORT_ES6=1 -sENVIRONMENT=node -sEXPORTED_FUNCTIONS=_malloc,_free \
            -sEXPORTED_RUNTIME_METHODS=HEAPU8,HEAP32 -o build/readers/judge/parts.mjs
    fi
    if [ "$name" = lzw ]; then
        mkdir -p build/readers
        emcc -std=gnu11 -O2 -Wall -Wextra -Werror -msimd128 -mrelaxed-simd -Inative -Inative/test native/test/readers/lzw.c \
            -sNODERAWFS=1 -sEXIT_RUNTIME=1 -sALLOW_MEMORY_GROWTH=1 -o build/readers/lzw.cjs
    fi
    if [ "$name" = deflate ]; then
        mkdir -p build/readers
        emcc -std=gnu11 -O2 -Wall -Wextra -Werror -msimd128 -mrelaxed-simd -Inative -Inative/test native/test/readers/deflate.c \
            -sNODERAWFS=1 -sEXIT_RUNTIME=1 -sALLOW_MEMORY_GROWTH=1 -o build/readers/deflate.cjs
    fi
    case $name in
        # With its own reader for containers. sharp uses the reader of the demuxer.
        webp | vp8) library libwebp -lwebp -lsharpyuv ;;
        jpeg) library libjpeg -ljpeg ;;
    esac
    node "native/test/readers/$name.mjs"
done
