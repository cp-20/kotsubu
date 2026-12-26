#!/usr/bin/env bash
# base-judge.sh: the judge on the commit before this branch
{
cd "$(dirname "$0")/../.."
export BUILD_DIR=$PWD/build/native OUT_DIR=$PWD/build/wasm
git apply -R native/proto/ours.patch || exit 1
bash scripts/one-cpu.sh bash native/compact.sh > "$OUT/compact.txt" 2>&1 || exit 1; cp build/wasm/raster.{wasm,mjs} dist/wasm/; cp -r src/. dist/
rm -rf native/proto; find native -maxdepth 1 -type d -name 'vp8?*' -exec rm -r {} +
bash native/test/readers/run.sh judge | tail -1 | cut -c1-200; CPUS=4 node native/test/readers/judge.mjs 1500 77
exit; }
