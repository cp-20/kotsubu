#!/usr/bin/env bash
source "$(dirname "$0")/env.sh"
mkdir -p "$BUILD_DIR" "$OUT_DIR"
if [[ ${RELINK_ONLY:-0} != 1 ]]; then
    bash deps.sh
    bash complete/tiff-deps.sh
    bash complete/avif-deps.sh
    bash complete/heic-deps.sh
fi
bash compact.sh
bash complete/rare-build.sh
bash complete/avif-link.sh
bash complete/heic-link.sh
bash notices.sh "$OUT_DIR"
python3 complete/notices.py
if grep -aFl -e "$HOME/" -e "$BUILD_DIR/" -e "$here/" "$OUT_DIR"/*.wasm; then
    echo "Local paths in deployment modules" >&2
    exit 1
fi
wc -c "$OUT_DIR"/{raster,rare,avif,heic}.wasm
