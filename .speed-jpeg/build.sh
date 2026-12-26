#!/usr/bin/env bash
# build.sh NAME...: the packages build/NAME from .speed-jpeg/v/NAME.src, on the lab server or GitHub
set -euo pipefail
: "${LOG:=/tmp}"
[ -f dist/node.mjs ] || { echo "no dist"; exit 1; }
for name; do
    sum=$(sha256sum < ".speed-jpeg/v/$name.src"); [ "$(cat "build/$name/sum" 2>/dev/null)" = "$sum" ] && continue
    rm -rf "build/v/$name" "build/$name"; mkdir -p "build/v/$name/out"; tar xzf ".speed-jpeg/v/$name.src" -C "build/v/$name"
    OUT_DIR=$PWD/build/v/$name/out bash "build/v/$name/native/compact.sh" > "$LOG/compact-$name.log" 2>&1 || { echo "$name failed"; grep -E 'error|warning' "$LOG/compact-$name.log" | head -30; tail -c 1500 "$LOG/compact-$name.log"; exit 1; }
    mkdir -p build/$name; cp -a dist/. "build/$name/"
    cp "build/v/$name/out/"raster.{wasm,mjs} "build/$name/wasm/"; cp "build/v/$name/out/raster.mjs.symbols" "build/$name/symbols"; echo "$sum" > "build/$name/sum"
    echo "$name $(stat -c %s "build/$name/wasm/raster.wasm") $(sha256sum < "build/$name/wasm/raster.wasm" | cut -c1-12)"
done
