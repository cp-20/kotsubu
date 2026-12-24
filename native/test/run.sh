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

# The files that each one needs. jpeg.c, lossy.c, vp8.c and zlib.c include their subject.
declare -A sources=(
    [svg]='svg/cover svg/document svg/draw svg/effects svg/filter svg/ink svg/marker svg/outline svg/paint svg/path svg/picture
        svg/sheet svg/style svg/svg svg/text svg/values checksums exif png-chunks'
    [exif]=exif [bmp]=bmp [weights]='areas lanczos' [resize]='resize areas lanczos' [planes]='planes lanczos'
    [shrink]='shrink areas lanczos'
    [zlib]='' [png]='checksums png-chunks png-reader zlib-reader' [gif]=gif-reader [jpeg]='planes lanczos'
    [png-models]='checksums output' [png-writer]='checksums deflate deflate-blocks output png-chunks png-writer'
    [output]=output [jpeg-writer]='jpeg-writer output test/other-cpu' [wide]=jpeg-wide
    [lossless]='vp8l vp8l-any vp8l-writer output' [predict]='vp8l vp8l-writer output' [lossy]=output [vp8]='' [webp]='exif webp-file planes lanczos vp8/decoder vp8/pixels'
    [tiff]='tiff-reader tiff-tags tiff-rows tiff-samples tiff-pixels tiff-lzw tiff-fax tiff-log tiff-jpeg jpeg-reader planes lanczos zlib-reader'
    [samples]='tiff-tags tiff-samples tiff-pixels tiff-rows tiff-lzw tiff-fax tiff-log tiff-jpeg jpeg-reader planes lanczos zlib-reader'
)
declare -A assembly=([zlib]=1 [jpeg]=1)
names=(exif bmp svg weights resize planes shrink zlib png png-writer png-models gif jpeg wide tiff samples output jpeg-writer lossless predict lossy vp8 webp)
patched() {
    cp "$BUILD_DIR/webp/src/$1" "$tmp/"
    for patch in "${@:2}"; do
        patch -s -f -F 0 "$tmp/$(basename "$1")" < "webp-$patch.patch"
    done
}
patched dec/vp8l_dec.c rows
for name in "${@:1:1}" $([[ $# == 0 ]] && echo "${names[@]}"); do
    files=()
    for file in ${sources[$name]}; do
        files+=("$file.c")
    done
    sanitizers='-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=undefined -fno-sanitize=alignment'
    for flags in "$sanitizers${COVERAGE:+ -fprofile-instr-generate -fcoverage-mapping -sNODERAWFS=1}" ${assembly[$name]:+-O3}; do
        # shellcheck disable=SC2086
        emcc -std=gnu11 $flags -msimd128 -Wall -Wextra -Werror \
            -I"$BUILD_DIR/prefix/include" -I"$BUILD_DIR/jpeg/src" -I"$BUILD_DIR/jpeg/out" -I"$BUILD_DIR/font" \
            -I"$tmp" -I. -I"$BUILD_DIR/webp" -I"$BUILD_DIR/webp/out" -DHAVE_CONFIG_H -DWEBP_REDUCE_CSP -DWEBP_REDUCE_SIZE \
            "test/$name.c" "${files[@]}" -L"$BUILD_DIR/prefix/lib" -ltiff -ljpeg -lpng -lz -lwebpdemux -lwebp -lsharpyuv \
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
