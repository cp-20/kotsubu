#!/usr/bin/env bash
# Link raster.wasm: the codec adapters, the readers, the SVG renderer, the
# resizers and the WebP encoders. raster.mjs.symbols has the names of the
# functions, for bench/stages.mjs. With SANITIZE=1, make a version for
# native/test/{module,memory}.mjs which stops at wrong accesses and at undefined
# behavior in our files, and reports all requests for memory.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
build=${BUILD_DIR:-"$here/build"}
out=${OUT_DIR:-"$here/dist"}
prefix="$build/prefix"
mkdir -p "$out"
tmp=$(mktemp -d "$build/worker.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
export EMCC_CORES=${EMCC_CORES:-1} BINARYEN_CORES=${BINARYEN_CORES:-1}

# libwebp decodes, and encodes stills losslessly if they have many colors. These
# faster or smaller versions of its files replace those in the library.
webp=(-DHAVE_CONFIG_H -DWEBP_REDUCE_CSP -DWEBP_REDUCE_SIZE -I"$here" -I"$build/webp" -I"$build/webp/out" "$here/webp-trees.c")
patched() {
    local file name
    file="$tmp/$(basename "$1")"
    cp "$build/webp/src/$1" "$file"
    for name in "${@:2}"; do
        patch -s -f -F 0 "$file" < "$here/webp-$name.patch"
    done
    webp+=("$file")
}
patched enc/vp8l_enc.c pack
patched enc/predictor_enc.c predict
patched enc/backward_references_enc.c search chain
patched utils/palette.c palette
patched dec/vp8l_dec.c rows

# The memory is limited, so do not claim more than necessary.
emscripten=$(dirname "$(readlink -f "$(command -v emcc)")")
cp "$emscripten/system/lib/emmalloc.c" "$tmp/"
patch -s -f -F 0 "$tmp/emmalloc.c" < "$here/emmalloc-grow.patch"
for file in "$tmp/emmalloc.c" "$emscripten/system/lib/libc/sbrk.c"; do
    emcc -O3 -DNDEBUG -fno-builtin -c "$file" -o "$tmp/$(basename "$file" .c).o"
done

# The font for texts in SVG files
mkdir -p "$build/font"
python3 "$here/svg/font.py" "$build/src/Abel-Regular.ttf" "$build/src/Abel-OFL.txt" "$build/font/font.h"

memory=("$tmp"/{emmalloc,sbrk}.o)
if [[ ${SANITIZE:-} ]]; then
    memory=("$here/test/record.c")
    mode=(-O1 -g2 -fsanitize=address,undefined -fno-sanitize=alignment,function,vptr,pointer-overflow -DRECORD_REQUESTS)
    settings=(-sENVIRONMENT=node -sSTACK_SIZE=8388608 -sINITIAL_MEMORY=1073741824 -sMAXIMUM_MEMORY=4294967296)
else
    # Binaryen would undo noinline for functions with a single caller. See simd.h.
    # The data and the stack take 1.2 MB of the memory. Pictures up to about 320 x 240
    # need less than the rest, so it doesn't have to grow for them.
    mode=(-O3 -flto)
    settings=(-sMALLOC=none -sENVIRONMENT=web -sFILESYSTEM=0
        -sSTACK_SIZE=524288 -sINITIAL_MEMORY=3145728 -sMAXIMUM_MEMORY=67108864 --emit-symbol-map
        -sBINARYEN_EXTRA_PASSES=--one-caller-inline-max-function-size=30)
fi
# Most of the work for an SVG file is in the others.
cold=()
for name in sheet style draw ink filter marker text picture svg; do
    emcc "${mode[@]}" ${COLD:--Oz} -DNDEBUG -msimd128 -I"$prefix/include" -I"$build/font" -c "$here/svg/$name.c" -o "$tmp/$name.o"
    cold+=("$tmp/$name.o")
done
emcc "${mode[@]}" "${settings[@]}" -DNDEBUG -DWEBP_DISABLE_STATS -msimd128 --no-entry \
    -I"$prefix/include" -I"$build/jpeg/src" -L"$prefix/lib" \
    "$here"/{apng,areas,bmp,checksums,codecs,deflate,deflate-blocks,exif,gif,gif-reader,jpeg-data,jpeg-reader,jpeg-wide,jpeg-writer,lanczos,memory,output,planes,png-chunks,png-reader,png-writer,resize,shrink,vp8l,vp8l-any,vp8l-codes,webp,webp-file,webp-reader,zlib-reader}.c \
    "$here"/svg/{cover,document,effects,outline,paint,path,values}.c "${cold[@]}" "$here"/vp8/{decoder,encoder,pixels}.c "$here"/complete/{codec,tiff,tiff-tags}.c "${webp[@]}" "${memory[@]}" \
    -ltiff -ljpeg -lz -lwebp -lsharpyuv \
    -Wl,--wrap=emscripten_resize_heap,--wrap=WebPEncode,--wrap=WebPPictureImportRGB,--wrap=WebPPictureImportRGBA \
    -sMODULARIZE=1 -sEXPORT_ES6=1 -sDYNAMIC_EXECUTION=0 -sABORTING_MALLOC=0 -sALLOW_MEMORY_GROWTH=1 \
    -sEXPORTED_FUNCTIONS=_malloc,_free,_realloc,_memalign -sEXPORTED_RUNTIME_METHODS=HEAPU8,HEAPU32 \
    -sINCOMING_MODULE_JS_API=instantiateWasm,printErr,print -o "$out/raster.mjs"
wc -c "$out"/raster.{wasm,mjs}
