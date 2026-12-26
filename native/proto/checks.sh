#!/usr/bin/env bash
# checks.sh: on GitHub Actions (gha -p 10 -b -T "emscripten lean cbmc z3" -a ffmpeg): each part checks something else
{ # Read all of it first: the experiments, and this file with them, are deleted at once
set -uo pipefail
cd "$(dirname "$0")/../.."
export BUILD_DIR=$PWD/build/native OUT_DIR=$PWD/build/wasm
module() { bash scripts/one-cpu.sh bash native/compact.sh > "$OUT/compact.txt" 2>&1 || { tail -20 "$OUT/compact.txt"; exit 1; }; cp build/wasm/raster.{wasm,mjs} dist/wasm/; cp -r src/. dist/; }
rm -rf native/proto; find native -maxdepth 1 -type d -name 'vp8?*' -exec rm -r {} + # only experiments
case $PART in
1) bash native/test/prove.sh; e=$?; node native/test/vectors.mjs --write; cp docs/simd.md "$OUT/"; exit $e ;;
2) node native/proofs/memory/prove.mjs --missing; e=$?; node native/proofs/memory/prove.mjs --file vp8/encoder.c --file webp.c --shard 1/3 && exit $e ;;
3|4) node native/proofs/memory/prove.mjs --file vp8/encoder.c --file webp.c --shard $((PART - 1))/3 ;;
5) module; bash native/test/readers/run.sh vp8 trails results && node native/test/readers/results.mjs 5000 77 ;;
6) module; bash native/test/readers/run.sh judge && CPUS=4 node native/test/readers/judge.mjs 1500 77 ;;
7) bash scripts/test-native.sh module ;;
8) # The judge has to notice an encoder that leaves out waves of more than a whole step.
   sed -i 's/\.least = 0\.55f, \.least_slope = 0\.08f/.least = 0.75f, .least_slope = 0.08f/' native/vp8/encoder.c; git diff --stat -- native/vp8/encoder.c; module
   bash native/test/readers/run.sh judge > "$OUT/planted.txt" 2>&1; e=$?; grep -c "each level is right" "$OUT/planted.txt"; tail -3 "$OUT/planted.txt" | cut -c1-300; [[ $e != 0 ]] && grep -q "each level is right" "$OUT/planted.txt" ;;
9) for t in lossy=800 unseen webp vp8; do bash scripts/one-cpu.sh bash native/test/run.sh "${t%%=*}" $([[ $t != *=* ]] || echo "${t#*=}") || exit 1; done
   bash scripts/one-cpu.sh bash native/test/simd.sh; bash native/proofs/check.sh ;;
10) module; npm test ;;
esac
exit; }
