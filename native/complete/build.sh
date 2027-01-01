#!/usr/bin/env bash
source "$(dirname "$0")/env.sh"
mkdir -p "$BUILD_DIR" "$OUT_DIR"
bash svg/font.sh
node parts.mjs
bash complete/avif-link.sh
node notices.mjs
if grep -aFl -e "$HOME/" -e "$BUILD_DIR/" -e "$here/" "$OUT_DIR"/*.wasm; then
    echo "Local paths in deployment modules" >&2
    exit 1
fi
wc -c "$OUT_DIR"/{core,{read,write}-*,avif-{write,read},heic}.wasm
