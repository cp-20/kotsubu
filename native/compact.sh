#!/usr/bin/env bash
# Link raster.wasm: the codec adapters, the readers, the resizers and the
# WebP encoders. With SANITIZE=1, make a version for native/test/module.mjs
# which stops at wrong accesses and at undefined behavior in our files.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
build=${BUILD_DIR:-"$here/build"}
out=${OUT_DIR:-"$here/dist"}
prefix="$build/prefix"
mkdir -p "$out"
tmp=$(mktemp -d "$build/worker.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
export EMCC_CORES=${EMCC_CORES:-1} BINARYEN_CORES=${BINARYEN_CORES:-1}
export CARGO_TARGET_DIR="$build/rust"
# Source locations for Rust panics survive stripping. Keep the host's
# Cargo cache, toolchain and checkout paths out of the distributed Wasm.
# Cargo's unit separator also works when the build path contains spaces.
rustflags=(
    -Ctarget-feature=+simd128
    "--remap-path-prefix=${CARGO_HOME:-$HOME/.cargo}=cargo-home"
    "--remap-path-prefix=$(rustc --print sysroot)=rust-sysroot"
    "--remap-path-prefix=$here=worker"
)
export CARGO_ENCODED_RUSTFLAGS
CARGO_ENCODED_RUSTFLAGS=$(IFS=$'\x1f'; printf '%s' "${rustflags[*]}")
cargo build --locked --release --target wasm32-unknown-emscripten --manifest-path "$here/parsers/Cargo.toml"

# libwebp decodes, and encodes stills losslessly if they have many colors. These
# faster or smaller versions of its files replace those in the library.
webp=(-DHAVE_CONFIG_H -I"$here" -I"$build/webp" -I"$build/webp/out" "$here/webp-trees.c")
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

memory=("$tmp"/{emmalloc,sbrk}.o)
if [[ ${SANITIZE:-} ]]; then
    memory=()
    mode=(-O1 -g2 -fsanitize=address,undefined -fno-sanitize=alignment,function,vptr,pointer-overflow
        -sENVIRONMENT=node -sSTACK_SIZE=8388608 -sINITIAL_MEMORY=1073741824 -sMAXIMUM_MEMORY=4294967296)
else
    # Binaryen would undo noinline for functions with a single caller. See simd.h.
    mode=(-O3 -flto -sMALLOC=none -sENVIRONMENT=web -sFILESYSTEM=0
        -sSTACK_SIZE=524288 -sINITIAL_MEMORY=1835008 -sMAXIMUM_MEMORY=67108864
        -sBINARYEN_EXTRA_PASSES=--one-caller-inline-max-function-size=30)
fi
emcc "${mode[@]}" -DNDEBUG -DWEBP_DISABLE_STATS -msimd128 --no-entry \
    -I"$prefix/include" -I"$build/jpeg/src" -L"$prefix/lib" \
    "$here"/{codecs,gif,gif-reader,jpeg-reader,lanczos,memory,output,planes,png-reader,resize,shrink,vp8l,webp,webp-reader,zlib-reader}.c \
    "$here"/vp8/encoder.c "$here"/complete/{codec,tiff}.c "${webp[@]}" "${memory[@]}" \
    "$build/rust/wasm32-unknown-emscripten/release/libparsers.a" \
    -ltiff -ljpeg -lpng -lz -lwebpdemux -lwebp -lsharpyuv \
    -Wl,--wrap=emscripten_resize_heap \
    -sMODULARIZE=1 -sEXPORT_ES6=1 -sDYNAMIC_EXECUTION=0 -sABORTING_MALLOC=0 -sALLOW_MEMORY_GROWTH=1 \
    -sEXPORTED_FUNCTIONS=_malloc,_free -sEXPORTED_RUNTIME_METHODS=HEAPU8,HEAPU32 \
    -sINCOMING_MODULE_JS_API=instantiateWasm,printErr,print -o "$out/raster.mjs"
wc -c "$out"/raster.{wasm,mjs}
