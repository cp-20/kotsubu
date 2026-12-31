#!/usr/bin/env bash
# Link raster.wasm: the codec adapters, the readers, the SVG renderer, the
# resizers and the WebP encoders. raster.wasm.symbols has the names of the
# functions, for native/test/relaxed.mjs. With SANITIZE=1, make a version for
# native/test/{module,memory}.mjs which stops at wrong accesses and at undefined
# behavior in our files, and reports all requests for memory. With COUNT=1, it's
# one for native/test/passes.mjs, which counts the passes through loops. With REFUSE=1,
# native/test/readers/refusals.mjs can let any request for memory fail, and with both,
# test/properties/states.mjs. With COVERAGE=1, it counts how often
# each condition of the C code is true and false, for test/properties/coverage.mjs.
# With RELAXED=0, the module has no relaxed SIMD instructions, for runtimes that don't know them.
# It makes the same files, but takes longer in V8.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
build=${BUILD_DIR:-"$here/build"}
out=${OUT_DIR:-"$here/dist"}
mkdir -p "$out"
tmp=$(mktemp -d "$build/worker.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
export EMCC_CORES=${EMCC_CORES:-1} BINARYEN_CORES=${BINARYEN_CORES:-1}

# The memory is limited, so do not claim more than necessary.
emscripten=$(dirname "$(readlink -f "$(command -v emcc)")")
cp "$emscripten/system/lib/emmalloc.c" "$tmp/"
patch -s -f -F 0 "$tmp/emmalloc.c" < "$here/emmalloc-grow.patch"
for file in "$tmp/emmalloc.c" "$emscripten/system/lib/libc/sbrk.c"; do
    emcc -O3 -DNDEBUG -fno-builtin -c "$file" -o "$tmp/$(basename "$file" .c).o"
done

# The font for texts in SVG files
mkdir -p "$build/font"
node "$here/svg/font.mjs" "$build/src/Abel-Regular.ttf" "$build/src/Abel-OFL.txt" "$build/font/font.h"

memory=("$tmp"/{emmalloc,sbrk}.o)
if [[ ${SANITIZE:-} ]]; then
    memory=("$here/test/record.c")
    mode=(-O1 -g2 -fsanitize=address,undefined,float-cast-overflow -fno-sanitize=alignment,function,vptr,pointer-overflow -DRECORD_REQUESTS)
    settings=(-sENVIRONMENT=node -sSTACK_SIZE=8388608 -sINITIAL_MEMORY=1073741824 -sMAXIMUM_MEMORY=4294967296)
elif [[ ${COUNT:-} ]]; then
    # The else in front of a body has nothing to do with one inside of it.
    mode=(-O1 -DCOUNT_PASSES -Wno-empty-body -Wno-dangling-else)
    settings=(-sMALLOC=none -sENVIRONMENT=node -sSTACK_SIZE=1048576 -sINITIAL_MEMORY=67108864 -sMAXIMUM_MEMORY=1073741824)
elif [[ ${COVERAGE:-} ]]; then
    memory+=("$here/test/coverage.c")
    # Without -g, the places of the conditions would be missing in the module.
    mode=(-O1 -g -fprofile-instr-generate -fcoverage-mapping)
    settings=(-sMALLOC=none -sSTANDALONE_WASM -sFILESYSTEM=0 -sSTACK_SIZE=1048576 -sINITIAL_MEMORY=4194304 -sMAXIMUM_MEMORY=1073741824)
else
    # Binaryen would undo noinline for functions with a single caller. See simd.h.
    # The data and the stack take 1.2 MB of the memory. Pictures up to about 320 x 240
    # need less than the rest, so it doesn't have to grow for them.
    mode=(-O3 -flto)
    settings=(-sMALLOC=none -sSTANDALONE_WASM -sFILESYSTEM=0
        -sSTACK_SIZE=524288 -sINITIAL_MEMORY=3145728 -sMAXIMUM_MEMORY=67108864 --emit-symbol-map
        -sBINARYEN_EXTRA_PASSES=--one-caller-inline-max-function-size=30)
fi
# The versions for tests use the JavaScript of Emscripten. That is asynchronous, so the
# module of the package needs none of it, see src/engine/instance.mjs.
if [[ ${SANITIZE:-}${COUNT:-} ]]; then
    output=(-DEMSCRIPTEN_JAVASCRIPT -sMODULARIZE=1 -sEXPORT_ES6=1 -sDYNAMIC_EXECUTION=0 -sEXPORTED_RUNTIME_METHODS=HEAPU8,HEAPU32
        -sINCOMING_MODULE_JS_API=instantiateWasm,printErr,print -o "$out/raster.mjs")
else
    output=("$here/grow.c" -o "$out/raster.wasm")
fi
simd=(-msimd128 -mrelaxed-simd)
[[ ${RELAXED:-1} == 1 ]] || simd=(-msimd128)
# Two headers with the same name for different things: promises would say something else, depending on the order.
names=(-Werror=macro-redefined)
if [[ ${REFUSE:-} ]]; then
    memory+=("$here/test/refuse.c")
    names+=(${SANITIZE:+-DRECORDS_TOO})
    names+=(-DRECORD_REQUESTS -D{malloc=refusing_malloc,calloc=refusing_calloc,realloc=refusing_realloc,aligned_alloc=refusing_aligned_alloc,try_malloc=refusing_try_malloc,try_calloc=refusing_try_calloc})
fi
# Most of the work for an SVG file is in the others.
cold=()
for name in sheet style draw ink filter marker text picture svg; do
    emcc "${mode[@]}" ${COLD:--Oz} -DNDEBUG "${simd[@]}" "${names[@]}" -I"$build/font" -c "$here/svg/$name.c" -o "$tmp/$name.o"
    cold+=("$tmp/$name.o")
done
# Its loops are short: with -O3 it would be twice as large.
emcc "${mode[@]}" ${COLD:--Os} -DNDEBUG "${simd[@]}" "${names[@]}" -c "$here/look.c" -o "$tmp/look.o"
cold+=("$tmp/look.o")
emcc "${mode[@]}" "${settings[@]}" -DNDEBUG "${simd[@]}" "${names[@]}" --no-entry \
    "$here"/{alpha-mask,alpha-reader,apng,areas,bmp,checksums,codecs,deflate,deflate-blocks,deflate-parts,deflate-paths,exif,format-choice,gif,gif-planes,gif-reader,jpeg-data,jpeg-look,jpeg-reader,jpeg-repack,jpeg-wide,jpeg-writer,lanczos,marks,memory,output,planes,png-chunks,png-reader,png-writer,profile,resize,shrink,strips,tiff-fax,tiff-jpeg,tiff-log,tiff-lzw,tiff-pixels,tiff-reader,tiff-rows,tiff-samples,tiff-tags,unseen,vp8l,vp8l-any,vp8l-codes,vp8l-colors,vp8l-picture,vp8l-predict,vp8l-reader,vp8l-symbols,vp8l-writer,webp,webp-animation,webp-choice,webp-file,webp-near,webp-reader,zlib-reader}.c \
    "$here"/svg/{cover,document,effects,outline,paint,path,values}.c "${cold[@]}" "$here"/vp8/{decoder,encoder,pixels}.c "$here"/complete/codec.c "${memory[@]}" \
    -Wl,--wrap=emscripten_resize_heap \
    -sABORTING_MALLOC=0 -sALLOW_MEMORY_GROWTH=1 -sEXPORTED_FUNCTIONS=_malloc,_free,_realloc,_memalign "${output[@]}"
if [[ ! ${SANITIZE:-}${COUNT:-}${COVERAGE:-} ]]; then
    "$emscripten/../bin/wasm-dis" "$out/raster.wasm" -o "$tmp/raster.wat"
    if [[ ${RELAXED:-1} == 1 ]]; then
        node "$here/test/relaxed.mjs" "$tmp/raster.wat" "$out/raster.wasm.symbols"
    elif grep -q "\.relaxed_" "$tmp/raster.wat"; then
        echo "There are still relaxed SIMD instructions." >&2
        exit 1
    fi
fi
wc -c "$out/raster.wasm"
