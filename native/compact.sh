#!/usr/bin/env bash
# Link only the codec APIs, the streaming Rust resizer and the Worker entry.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
build=${BUILD_DIR:-"$here/build"}
out=${OUT_DIR:-"$here/dist"}
prefix="$build/prefix"
gif="$here/libnsgif"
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
features=(--features emoji,wide)
for option in LIVE_GIF LIVE_HALF LIVE_STATS LIVE_OPACITY LIVE_WRITER; do
    [[ ${!option:-0} == [01] ]] || { echo "$option must be 0 or 1" >&2; exit 2; }
done
if [[ ${LIVE_WRITER:-0} == 1 && ( ${LIVE_GIF:-0} != 1 || ${WEBP_SIMD:-1} != 1 ) ]]; then
    echo 'LIVE_WRITER requires LIVE_GIF=1 and WEBP_SIMD=1' >&2
    exit 2
fi
if [[ ${LIVE_GIF:-0} == 1 ]]; then
    if [[ ${LIVE_OPACITY:-1} == 1 && ${WEBP_PACK:-1} != 1 ]]; then
        echo 'LIVE_OPACITY needs the VP8L bit writer from WEBP_PACK' >&2
        exit 2
    fi
fi
if [[ ${RESIZE_SIMD:-1} == 0 ]]; then
    features+=(--features scalar)
fi
if [[ ${LIVE_GIF:-0} == 1 && ${LIVE_HALF:-1} == 1 && ${RESIZE_SIMD:-1} == 1 ]]; then
    features+=(--features half-simd)
fi
cargo build --locked --release "${features[@]}" --target wasm32-unknown-emscripten \
    --manifest-path "$here/resize/Cargo.toml"
extra=(-sMALLOC=emmalloc -I"$build/jpeg/src" "$here"/complete/{codec,tiff}.c)
if [[ ${RESIZE_SIMD:-1} == 1 ]]; then
    extra+=(-DRESIZE_SIMD)
fi
if [[ ${JPEG_SIMD:-1} == 1 ]]; then
    extra+=(-DJPEG_SIMD "$here/jpeg-color.c")
fi
source "$here/codec-sources.sh"
worker_jpeg_sources

# wasm32 has 32-bit pointers but native i64 loads and shifts. Use
# libdeflate's 64-bit bit buffer and match copies for the PNG reader.
mkdir -p "$tmp/libdeflate"
cp -R "$build"/libdeflate/{libdeflate.h,lib} "$tmp/libdeflate/"
sed 's/^typedef size_t machine_word_t;$/typedef uint64_t machine_word_t;/' \
    "$build/libdeflate/common_defs.h" > "$tmp/libdeflate/common_defs.h"
grep -q '^typedef uint64_t machine_word_t;' "$tmp/libdeflate/common_defs.h"
extra+=("$tmp/libdeflate/lib/deflate_decompress.c" "$here/proxy-png.c" -ldeflate -DPNG_PAETH)
formats=(-ltiff -ljpeg -lpng -lz -lwebpdemux)
memory=67108864
initial=1048576
stack=524288
worker_webp_sources
decoder="$gif/gif.c"
if [[ ${LIVE_GIF:-0} == 1 ]]; then
    decoder="$tmp/nsgif-live.c"
    patch -s -f -F 0 -o "$decoder" "$gif/gif.c" < "$here/live/decode.patch"
    extra+=(-I"$here/live")
    if [[ ${LIVE_STATS:-1} == 1 && ${WEBP_SIMD:-1} == 1 ]]; then
        python3 "$here/live/stats.py" "$tmp/frame.c"
    fi
    if [[ ${LIVE_WRITER:-0} == 1 ]]; then
        python3 "$here/live/writer.py" "$tmp"
    fi
    if [[ ${LIVE_OPACITY:-1} == 1 ]]; then
        patch -s -f -F 0 -o "$tmp/live-alpha.c" "$build/webp/src/enc/alpha_enc.c" \
            < "$here/live/opacity.patch"
        test -f "$tmp/pack.c"
        printf '\n#include "opacity.h"\n' >> "$tmp/pack.c"
        extra+=(-DLIVE_OPACITY "$tmp/live-alpha.c")
    fi
fi
emcc -O3 -DNDEBUG -DWEBP_DISABLE_STATS -flto -msimd128 --no-entry -I"$prefix/include" -L"$prefix/lib" \
    -I"$gif" "$decoder" "$gif/lzw.c" "$here"/{codecs,gif}.c "${extra[@]}" \
    "$build/rust/wasm32-unknown-emscripten/release/libthumbnail_resize.a" \
    "${formats[@]}" -lwebpmux -lwebp -lsharpyuv \
    -sMODULARIZE=1 -sEXPORT_ES6=1 -sENVIRONMENT=web -sDYNAMIC_EXECUTION=0 \
    -sFILESYSTEM=0 -sALLOW_MEMORY_GROWTH=1 -sINITIAL_MEMORY="$initial" \
    -sMAXIMUM_MEMORY="$memory" -sSTACK_SIZE="$stack" -sABORTING_MALLOC=0 \
    -sEXPORTED_FUNCTIONS=_malloc,_free -sEXPORTED_RUNTIME_METHODS=HEAPU8,HEAPU32 \
    -sINCOMING_MODULE_JS_API=instantiateWasm,printErr,print -o "$out/raster.mjs"
wc -c "$out"/raster.{wasm,mjs}
