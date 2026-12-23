#!/usr/bin/env bash
# Compare the native code with exact models and with the usual libraries, for
# random input. Each check is built with Emscripten's sanitizers and runs in
# Node, so it uses the same SIMD instructions as the package. They can't see
# what assembly does. There is C code for them which does the same, and these
# checks run again with the assembly.
#
#   run.sh [NAME [ROUNDS]]
source "$(dirname "$0")/../complete/env.sh"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

# The files that each one needs. jpeg.c, lossy.c and zlib.c include their subject.
declare -A sources=(
    [resize]='resize lanczos' [planes]='planes lanczos' [shrink]=shrink
    [zlib]='' [png]='png-reader zlib-reader' [gif]=gif-reader [jpeg]='planes lanczos'
    [lossless]='vp8l output' [lossy]=output [webp]=''
)
declare -A assembly=([zlib]=1 [jpeg]=1)
names=(resize planes shrink zlib png gif jpeg lossless lossy webp)
cp "$BUILD_DIR/webp/src/dec/vp8l_dec.c" "$tmp/"
patch -s -f -F 0 "$tmp/vp8l_dec.c" < webp-rows.patch
for name in "${@:1:1}" $([[ $# == 0 ]] && echo "${names[@]}"); do
    files=()
    for file in ${sources[$name]}; do
        files+=("$file.c")
    done
    for flags in '-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=undefined -fno-sanitize=alignment' ${assembly[$name]:+-O3}; do
        # shellcheck disable=SC2086
        emcc -std=gnu11 $flags -msimd128 -Wall -Wextra -Werror \
            -I"$BUILD_DIR/prefix/include" -I"$BUILD_DIR/jpeg/src" -I"$BUILD_DIR/jpeg/out" \
            -I"$tmp" -I"$BUILD_DIR/webp" -I"$BUILD_DIR/webp/out" -DHAVE_CONFIG_H \
            "test/$name.c" "${files[@]}" -L"$BUILD_DIR/prefix/lib" -ljpeg -lpng -lz -lwebpdemux -lwebp -lsharpyuv \
            -sALLOW_MEMORY_GROWTH=1 -sINITIAL_MEMORY=67108864 -sSTACK_SIZE=1048576 \
            -sENVIRONMENT=node -sEXIT_RUNTIME=1 -o "$tmp/$name.cjs"
        node "$tmp/$name.cjs" "${@:2:1}"
    done
done
