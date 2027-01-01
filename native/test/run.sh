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

# The files that each one needs. avif-look.c, choice.c, codes.c, effects.c, gif-tries.c, jpeg.c, jpeg-look.c, look.c, lossy.c, vp8.c, vp8l-reader.c, ways.c, webp-near.c and zlib.c
# include their subject.
declare -A sources=(
    [svg]='svg/cover svg/document svg/draw svg/effects svg/filter svg/ink svg/marker svg/outline svg/paint svg/path svg/picture
        svg/sheet svg/style svg/svg svg/text svg/values checksums exif png-chunks'
    [effects]='svg/cover svg/effects svg/outline svg/values' [exif]=exif [format-choice]=format-choice [profile]=profile [bmp]=bmp [weights]='areas lanczos' [resize]='resize areas lanczos strips' [planes]='planes lanczos'
    [shrink]='shrink areas lanczos marks'
    [drawn]=''
    [zlib]='' [png]='checksums png-chunks png-reader zlib-reader' [gif]=gif-reader [gif-tries]='gif-reader gif-planes shrink resize strips areas lanczos marks' [gif-planes]='gif-planes gif-reader areas lanczos marks' [jpeg]='planes lanczos jpeg-data jpeg-wide'
    [png-models]='checksums output' [png-writer]='checksums deflate deflate-blocks deflate-parts deflate-paths output png-chunks png-writer'
    [output]=output [jpeg-writer]='jpeg-writer output test/other-cpu' [jpeg-repack]='jpeg-repack jpeg-reader jpeg-data jpeg-wide exif profile planes lanczos output' [wide]=jpeg-wide
    [lossless]='vp8l vp8l-any vp8l-writer output' [predict]='vp8l vp8l-writer output' [ways]='vp8l vp8l-writer output' [lossy]='output unseen' [vp8]=''
    [unseen]='unseen marks alpha-mask vp8/encoder vp8l vp8l-any vp8l-writer output'
    [webp]='exif webp-file planes lanczos vp8/decoder vp8/pixels vp8l-reader vp8l-codes vp8l-colors vp8l-picture vp8l-predict vp8l-symbols alpha-reader'
    [webp-near]='' [look]='output unseen vp8/encoder' [choice]='' [codes]='' [vp8l-reader]='vp8l-codes vp8l-colors vp8l-predict vp8l-symbols'
    [vp8l-transforms]='vp8l-colors vp8l-predict'
    [tiff]='tiff-reader tiff-tags tiff-rows tiff-samples tiff-pixels tiff-lzw tiff-fax tiff-log tiff-jpeg jpeg-reader jpeg-data jpeg-wide planes lanczos zlib-reader'
    [av1-encoder]='av1/encoder-angles av1/encoder-guesses output' [av1-tries]='av1/encoder-angles av1/transforms av1/transforms-wide' [avif-writer]='avif-writer av1/encoder av1/encoder-angles av1/encoder-guesses output'
    [jpeg-look]='look output vp8/encoder'
    [avif-look]='av1/encoder av1/encoder-angles av1/encoder-guesses look output vp8/encoder'
    [av1-decoder]='av1/coefficients av1/decoder av1/headers av1/later-modes av1/later-vectors av1/modes av1/motion av1/movie av1/noise av1/transforms av1/transforms-wide'
    [av1-movie]='av1/coefficients av1/decoder av1/headers av1/later-modes av1/later-vectors av1/modes av1/motion av1/movie av1/noise av1/transforms av1/transforms-wide'
    [avif-reader]='test/avif-wild avif-cell avif-colors avif-file avif-fit avif-reader av1/coefficients av1/decoder av1/headers av1/later-modes av1/later-vectors av1/modes av1/motion av1/movie av1/noise av1/transforms av1/transforms-wide areas lanczos marks resize shrink strips'
    [hevc]='heic-cell avif-colors avif-file avif-fit avif-reader hevc/decoder hevc/headers hevc/parse hevc/pixels-8 hevc/pixels-16 hevc/tables hevc/transforms areas lanczos marks resize shrink strips'
    [samples]='tiff-tags tiff-samples tiff-pixels tiff-rows tiff-lzw tiff-fax tiff-log tiff-jpeg jpeg-reader jpeg-data jpeg-wide planes lanczos zlib-reader'
)
declare -A libraries=([av1-encoder]=-laom [avif-writer]='-lavif -laom' [av1-decoder]=-laom [av1-movie]=-laom [avif-reader]='-lavif -laom')
# The reader for AVIF files is the one for HEIC files, too.
declare -A defined=([hevc]=-DHEIC)
# These also run with -O3: with the assembly, or because the compiler treats floats in another way then.
declare -A optimized=([zlib]=1 [jpeg]=1 [weights]=1)
names=(exif format-choice profile bmp svg effects weights resize planes shrink drawn zlib png png-writer png-models gif gif-tries gif-planes jpeg wide tiff samples output jpeg-writer jpeg-repack lossless predict ways lossy unseen vp8 webp webp-near look choice vp8l-reader vp8l-transforms codes av1-encoder av1-tries avif-writer avif-look jpeg-look av1-decoder av1-movie avif-reader hevc)
if [[ $# == 0 ]]; then
    bash ../scripts/each.sh test/run.sh "${names[@]}"
    exit
fi
name=$1 files=()
for file in ${sources[$name]}; do
    files+=("$file.c")
done
# Variables that aren't set get a pattern, so a pointer that nobody set is never NULL by chance.
# With WRITER_SAYS, writers also check each value that they add to their bits (see proofs/memory/clean.h).
sanitizers='-O1 -g -ftrivial-auto-var-init=pattern -DWRITER_SAYS -fsanitize=address,undefined,float-cast-overflow -fno-sanitize-recover=undefined,float-cast-overflow -fno-sanitize=alignment'
for flags in "$sanitizers${COVERAGE:+ -fprofile-instr-generate -fcoverage-mapping -sNODERAWFS=1}" ${optimized[$name]:+-O3}; do
    # shellcheck disable=SC2086
    emcc -std=gnu11 $flags ${defined[$name]:-} -msimd128 -mrelaxed-simd -Wall -Wextra -Werror \
        -I"$BUILD_DIR/prefix/include" -I"$BUILD_DIR/jpeg/src" -I"$BUILD_DIR/jpeg/out" -I"$BUILD_DIR/font" \
        -I"$tmp" -I. -I"$BUILD_DIR/webp" -I"$BUILD_DIR/webp/out" -DHAVE_CONFIG_H \
        "test/$name.c" "${files[@]}" ${libraries[$name]:-} -L"$BUILD_DIR/prefix/lib" -ltiff -ljpeg -lpng -lz -lwebpdemux -lwebp -lsharpyuv \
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
