#!/usr/bin/env bash
# Compare the definitions of file formats with other decoders, and with our results: run.sh [NAME...]
set -euo pipefail
cd "$(dirname "$0")/../../.."
(cd native/proofs && lake build show judge)
# All of them, without the files that only have what they share
[ $# -gt 0 ] || set -- $(cd native/test/readers && ls *.mjs *.py | grep -vE '^(chromium|convert|libwebp|programs|sources)\.mjs$|common\.py$' | sed 's/\.[a-z]*$//' | sort -u)
for name in "$@"; do
    echo "== $name"
    if [ "$name" = judge ]; then
        mkdir -p build/readers/judge
        libraries=${BUILD_DIR:-native/build}
        emcc -std=gnu11 -O2 -Wall -Wextra -Werror -msimd128 -DHAVE_CONFIG_H -I"$libraries/prefix/include" -I"$libraries/webp" -I"$libraries/webp/out" \
            native/test/readers/judge{,-jpeg,-photo,-video}.c native/{areas,exif,lanczos,output,planes,resize,webp-file}.c native/vp8/{decoder,pixels}.c \
            -sALLOW_MEMORY_GROWTH=1 -sMODULARIZE=1 -sEXPORT_ES6=1 -sENVIRONMENT=node -sEXPORTED_FUNCTIONS=_malloc,_free \
            -sEXPORTED_RUNTIME_METHODS=HEAPU8,HEAP32 -o build/readers/judge/parts.mjs
    fi
    # libwebp with its own reader for containers and all settings of its encoder. sharp uses the reader of the demuxer.
    if [ "$name" = webp ] || [ "$name" = vp8 ]; then
        mkdir -p build/readers
        prefix=${BUILD_DIR:-native/build}/prefix
        emcc -O2 -Wall -Wextra -Werror -I"$prefix/include" native/test/readers/libwebp.c "$prefix"/lib/lib{webp,sharpyuv}.a -sALLOW_MEMORY_GROWTH=1 \
            -sMODULARIZE=1 -sEXPORT_ES6=1 -sENVIRONMENT=node -sEXPORTED_FUNCTIONS=_malloc,_free -sEXPORTED_RUNTIME_METHODS=HEAPU8,HEAP32 -o build/readers/libwebp.mjs
    fi
    if [ -f "native/test/readers/$name.mjs" ]; then
        node "native/test/readers/$name.mjs"
    else
        "${PYTHON:-python3}" "native/test/readers/$name.py"
    fi
done
