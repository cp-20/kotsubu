#!/usr/bin/env bash
source "$(dirname "$0")/env.sh"
mkdir -p "$BUILD_DIR/font" "$OUT_DIR"
get_font_file() {
    local name=$1 digest=$2
    local file="$BUILD_DIR/font/$name"
    if [[ ! -f $file ]]; then
        curl -fsSL --retry 2 \
            "https://raw.githubusercontent.com/google/fonts/9437b806936896fa1a8c812e561067a5f30f5933/ofl/abel/$name" \
            -o "$file.tmp"
        echo "$digest  $file.tmp" | sha256sum -c --status
        mv "$file.tmp" "$file"
    fi
    echo "$digest  $file" | sha256sum -c --status
}
get_font_file Abel-Regular.ttf 8809dcad25318225052f88333e208c5aad4adcb7b2c934c135735ec19aa410b4
get_font_file OFL.txt 4f4bc3806a1e55789c6ef75ca5fc628297b05292f74966474dc0d40324abc609
export CARGO_TARGET_DIR="$BUILD_DIR/rust-rare"
flags=(
    -C link-arg=--max-memory=50331648 -C link-arg=-zstack-size=1048576
    "--remap-path-prefix=${CARGO_HOME:-$HOME/.cargo}=cargo"
    "--remap-path-prefix=$here=worker"
    "--remap-path-prefix=$(rustc --print sysroot)=sysroot"
)
export CARGO_ENCODED_RUSTFLAGS
CARGO_ENCODED_RUSTFLAGS=$(IFS=$'\x1f'; printf '%s' "${flags[*]}")
cargo build --release --locked --manifest-path complete/rare/Cargo.toml --target wasm32-unknown-unknown
optimizer=${WASM_OPT:-${EMSDK:?Activate emsdk or set WASM_OPT}/upstream/bin/wasm-opt}
"$optimizer" -Oz --enable-sign-ext --enable-mutable-globals --enable-bulk-memory \
    --enable-bulk-memory-opt --enable-nontrapping-float-to-int --enable-simd \
    --enable-multivalue --enable-reference-types --enable-extended-const \
    --strip-debug --strip-producers \
    "$CARGO_TARGET_DIR/wasm32-unknown-unknown/release/proxy_rare.wasm" -o "$OUT_DIR/rare.wasm"
