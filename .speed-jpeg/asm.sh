#!/usr/bin/env bash
set -euo pipefail
: "${LOG:?only on lab}"
name=$1
fn=${2:-narrow_turn}
i=$(awk -F: -v f="$fn" '$2==f {print $1}' "build/$name/symbols")
out="build/asm-$name-$fn.txt"
echo "$name $fn $i"
node --wasm-enforce-bounds-checks --no-liftoff --no-wasm-lazy-compilation --print-wasm-code-function-index="$i" -e 'new WebAssembly.Module(require("fs").readFileSync(process.argv[1]))' "build/$name/wasm/raster.wasm" > "$out"
head -7 "$out"
true
