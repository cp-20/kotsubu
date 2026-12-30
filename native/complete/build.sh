#!/usr/bin/env bash
source "$(dirname "$0")/env.sh"
mkdir -p "$BUILD_DIR" "$OUT_DIR"
if [[ ${RELINK_ONLY:-0} != 1 ]]; then
    bash svg/font.sh
    bash complete/avif-deps.sh
    bash complete/heic-deps.sh
fi
node parts.mjs
bash complete/avif-link.sh
bash complete/heic-link.sh
node notices.mjs
if grep -aFl -e "$HOME/" -e "$BUILD_DIR/" -e "$here/" "$OUT_DIR"/*.wasm; then
    echo "Local paths in deployment modules" >&2
    exit 1
fi
wc -c "$OUT_DIR"/{core,{read,write}-*,avif-{write,read,library},heic}.wasm
