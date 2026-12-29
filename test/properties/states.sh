#!/usr/bin/env bash
# Build what states.mjs needs, into build/states/: states.sh [wrong] [lanes] [refused] [filled]
#   wrong    the module with the sanitizers
#   lanes    the same, but the lanes of the JPEG reader also take small files, with short lists and few places for markers, and progressive ones are read in parts
#   refused  the same as wrong, and any request for memory can fail
#   filled   the module of the package, but new blocks and the stack are full of a certain byte
# And always the writer of libjpeg-turbo for JPEG files. dist/ has to be there.
set -euo pipefail
cd "$(dirname "$0")/../.."
export BUILD_DIR=${BUILD_DIR:-$PWD/build/native}
(( $# )) || set -- wrong lanes refused filled
mkdir -p build/readers build/states
prefix=$BUILD_DIR/prefix
emcc -O2 -I"$prefix/include" native/test/readers/libjpeg.c -L"$prefix/lib" -ljpeg -sALLOW_MEMORY_GROWTH=1 -sMODULARIZE=1 -sEXPORT_ES6=1 -sENVIRONMENT=node \
    -sEXPORTED_FUNCTIONS=_malloc,_free -sEXPORTED_RUNTIME_METHODS=HEAPU8,HEAP16,HEAP32,UTF8ToString -o build/readers/libjpeg.mjs &
for name; do
    case $name in
    wrong) SANITIZE=1 OUT_DIR=$PWD/build/states/wrong bash native/compact.sh & ;;
    refused) SANITIZE=1 REFUSE=1 OUT_DIR=$PWD/build/states/refused bash native/compact.sh & ;;
    filled) REFUSE=1 OUT_DIR=$PWD/build/states/filled bash native/compact.sh & ;;
    lanes)
        rm -rf build/states/source; mkdir -p build/states/source; cp -r native build/states/source/
        header=build/states/source/native/jpeg-lanes.h
        perl -0pi -e 's/(lane_limits = \{\n).*?\n\};/$1\t.blocks = 20, .bytes = 100, .interval = 2, .short_blocks = { 1, 1 }, .long_blocks = 1 << 20, .loss = 1 << 30, .least = LANES + 40, .share = 40, .first = 60, .most = 400,\n\t.list = 2 * ROUNDS + 60, .marks = 9, .cuts = 3, .pieces = LANES + 3,\n};/s' $header
        ! cmp -s native/jpeg-lanes.h $header
        sed -i 's/MOST_MARKS = 512,/MOST_MARKS = 9,/' $header
        grep -q 'MOST_MARKS = 9,' $header
        # Progressive files with more coefficients than this are read in parts, and their scans are kept.
        reader=build/states/source/native/jpeg-reader.c
        sed -i 's/MOST_COEFFICIENTS = 4 << 20,/MOST_COEFFICIENTS = 6000,/' $reader
        ! cmp -s native/jpeg-reader.c $reader
        SANITIZE=1 OUT_DIR=$PWD/build/states/lanes bash build/states/source/native/compact.sh & ;;
    none) ;;
    *) echo "Unknown: $name" >&2; exit 2 ;;
    esac
done
for job in $(jobs -p); do wait "$job"; done
