#!/usr/bin/env bash
# Compare the native code with exact models and with the usual libraries, for
# random input. Each check is built with Emscripten's sanitizers and runs in
# Node, so it uses the same SIMD instructions as the package. They can't see
# what assembly does. There is C code for them which does the same, and these
# checks run again with the assembly.
#
#   run.sh [NAME [ROUNDS [SEED]]]
#   COVERAGE='jpeg-reader.c jpeg-lanes.h' run.sh jpeg    the lines that it never reaches
source "$(dirname "$0")/../complete/env.sh"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

# The files that each one needs. jpeg.c, lossy.c and zlib.c include their subject.
declare -A sources=(
    [exif]=exif [bmp]=bmp [svg]='svg/cover svg/path svg/stamp svg/values' [resize]='resize lanczos' [planes]='planes lanczos' [shrink]=shrink
    [zlib]='' [png]='png-chunks png-reader zlib-reader' [gif]=gif-reader [jpeg]='planes lanczos'
    [lossless]='vp8l output' [lossy]=output [webp]=exif
)
declare -A assembly=([zlib]=1 [jpeg]=1)
names=(exif bmp svg resize planes shrink zlib png gif jpeg lossless lossy webp)
cp "$BUILD_DIR/webp/src/dec/vp8l_dec.c" "$tmp/"
patch -s -f -F 0 "$tmp/vp8l_dec.c" < webp-rows.patch
for name in "${@:1:1}" $([[ $# == 0 ]] && echo "${names[@]}"); do
    files=()
    for file in ${sources[$name]}; do
        files+=("$file.c")
    done
    sanitizers='-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=undefined -fno-sanitize=alignment'
    for flags in "$sanitizers${COVERAGE:+ -fprofile-instr-generate -fcoverage-mapping -sNODERAWFS=1}" ${assembly[$name]:+-O3}; do
        # shellcheck disable=SC2086
        emcc -std=gnu11 $flags -msimd128 -Wall -Wextra -Werror \
            -I"$BUILD_DIR/prefix/include" -I"$BUILD_DIR/jpeg/src" -I"$BUILD_DIR/jpeg/out" \
            -I"$tmp" -I"$BUILD_DIR/webp" -I"$BUILD_DIR/webp/out" -DHAVE_CONFIG_H \
            "test/$name.c" "${files[@]}" -L"$BUILD_DIR/prefix/lib" -ljpeg -lpng -lz -lwebpdemux -lwebp -lsharpyuv \
            -sALLOW_MEMORY_GROWTH=1 -sINITIAL_MEMORY=67108864 -sSTACK_SIZE=1048576 \
            -sENVIRONMENT=node -sEXIT_RUNTIME=1 -o "$tmp/$name.cjs"
        LLVM_PROFILE_FILE="$tmp/$name.raw" node "$tmp/$name.cjs" "${@:2:2}"
        [[ ! ${COVERAGE:-} ]] || break
    done
    if [[ ${COVERAGE:-} ]]; then
        llvm=$(dirname "$(command -v emcc)")/../bin
        "$llvm/llvm-profdata" merge -o "$tmp/$name.data" "$tmp/$name.raw"
        # shellcheck disable=SC2086
        "$llvm/llvm-cov" show "$tmp/$name.wasm" -instr-profile="$tmp/$name.data" --use-color=0 $COVERAGE | grep -E '^(/.*:$|  +[0-9]+\|  +0\|)'
    fi
done
