#!/usr/bin/env bash
source "$(dirname "$0")/../complete/env.sh"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
reject_configuration() {
    local reason=$1
    shift
    if env OUT_DIR="$tmp/rejected" "$@" bash compact.sh > "$tmp/options.log" 2>&1; then
        echo "invalid compact.sh configuration was accepted" >&2
        exit 1
    fi
    grep -Fq "$reason" "$tmp/options.log"
}
reject_configuration 'LIVE_WRITER must be 0 or 1' LIVE_WRITER=2
reject_configuration 'LIVE_WRITER requires LIVE_GIF=1' LIVE_WRITER=1 LIVE_GIF=0
reject_configuration 'WEBP_SIMD=1' LIVE_WRITER=1 LIVE_GIF=1 WEBP_SIMD=0
gif=$(realpath "$here/libnsgif")
"${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror -I"$gif" live/test-lzw.c \
    "$gif/lzw.c" -o "$tmp/test-lzw"
"$tmp/test-lzw"
build=$BUILD_DIR
patch -s -f -F 0 -o "$tmp/pack.c" "$build/webp/src/enc/vp8l_enc.c" < webp-pack.patch
printf '\n#include "opacity.h"\n' >> "$tmp/pack.c"
emcc -O3 -msimd128 -DHAVE_CONFIG_H -DWEBP_DISABLE_STATS -I"$build/webp" \
    -I"$build/webp/out" -I"$build/prefix/include" -I"$here" -I"$here/live" \
    "$tmp/pack.c" webp-trees.c live/test-alpha.c -L"$build/prefix/lib" -lwebp -lsharpyuv \
    -sSTACK_SIZE=524288 -sALLOW_MEMORY_GROWTH=1 -sENVIRONMENT=node -sFILESYSTEM=0 \
    -o "$tmp/test-alpha.cjs"
node "$tmp/test-alpha.cjs"
emcc -O3 -flto -msimd128 -DHAVE_CONFIG_H -DWEBP_DISABLE_STATS -I"$build/webp" \
    -I"$build/webp/out" -I"$build/prefix/include" -Wall -Wextra -Werror \
    live/test-residual.c -L"$build/prefix/lib" -lwebp -lsharpyuv \
    -sENVIRONMENT=node -sFILESYSTEM=0 -o "$tmp/test-residual.cjs"
node "$tmp/test-residual.cjs"
patch -s -f -F 0 -o "$tmp/frame.c" "$build/webp/src/enc/frame_enc.c" < webp-frame.patch
patch -s -f -F 0 -o "$tmp/range.c" "$build/webp/src/utils/bit_writer_utils.c" < webp-range.patch
python3 live/writer.py "$tmp" --compare
emcc -O3 -flto -msimd128 -DHAVE_CONFIG_H -DWEBP_DISABLE_STATS -I"$build/webp" \
    -I"$build/webp/out" -I"$build/prefix/include" -I"$tmp" -I"$here/live" \
    -Wall -Wextra -Werror "$tmp/carry.c" live/test-writer.c -L"$build/prefix/lib" -lwebp -lsharpyuv \
    -sALLOW_MEMORY_GROWTH=1 -sENVIRONMENT=node -sFILESYSTEM=0 -o "$tmp/test-writer.cjs"
node "$tmp/test-writer.cjs"
lean -j1 live/Half.lean
lean -j1 live/Offsets.lean
if ! lean -j1 --run live/Word.lean > "$tmp/word.tables"; then
    head -c 4000 "$tmp/word.tables" >&2
    exit 1
fi
reference="$build/webp/src/utils/bit_writer_utils.c"
python3 live/writer.py --check-tables "$reference" < "$tmp/word.tables"
sed '1s/^7 /6 /' "$tmp/word.tables" > "$tmp/changed.tables"
if python3 live/writer.py --check-tables "$reference" < "$tmp/changed.tables" 2> "$tmp/table.log"; then
    echo 'undetected normalization table change' >&2
    exit 1
fi
grep -Fq 'renormalization tables differ' "$tmp/table.log"
