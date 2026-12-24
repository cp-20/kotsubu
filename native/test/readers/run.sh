#!/usr/bin/env bash
# Compare the definitions of file formats with other decoders, and with our results: run.sh [NAME...]
set -euo pipefail
cd "$(dirname "$0")/../../.."
(cd native/proofs && lake build show judge)
# All of them, without the files that only have what they share
[ $# -gt 0 ] || set -- $(cd native/test/readers && ls *.mjs *.py | grep -vE '^(convert|programs|sources)\.mjs$|common\.py$' | sed 's/\.[a-z]*$//' | sort -u)
for name in "$@"; do
    echo "== $name"
    if [ "$name" = judge ]; then
        mkdir -p build/readers/judge
        emcc -std=gnu11 -O2 -Wall -Wextra -Werror -msimd128 -I"${BUILD_DIR:-native/build}/prefix/include" \
            native/test/readers/judge{,-jpeg,-photo}.c native/{areas,exif,lanczos,output,planes,resize}.c \
            -sALLOW_MEMORY_GROWTH=1 -sMODULARIZE=1 -sEXPORT_ES6=1 -sENVIRONMENT=node -sEXPORTED_FUNCTIONS=_malloc,_free \
            -sEXPORTED_RUNTIME_METHODS=HEAPU8,HEAP32 -o build/readers/judge/parts.mjs
    fi
    # The decoder of libwebp, which has its own reader for containers. sharp uses the one of the demuxer.
    if [ "$name" = webp ]; then
        mkdir -p build/readers/webp
        emcc -O2 "${BUILD_DIR:-native/build}/prefix/lib/libwebp.a" -sALLOW_MEMORY_GROWTH=1 -sMODULARIZE=1 -sEXPORT_ES6=1 -sENVIRONMENT=node \
            -sEXPORTED_FUNCTIONS=_malloc,_free,_WebPDecodeRGBA,_WebPFree -sEXPORTED_RUNTIME_METHODS=HEAPU8,HEAP32 -o build/readers/webp/libwebp.mjs
    fi
    if [ -f "native/test/readers/$name.mjs" ]; then
        node "native/test/readers/$name.mjs"
    else
        "${PYTHON:-python3}" "native/test/readers/$name.py"
    fi
done
