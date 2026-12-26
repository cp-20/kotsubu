set -uo pipefail
export OUT=$PWD/out; mkdir -p "$OUT"
(
export BUILD_DIR=$PWD/build/native
fresh() { OUT_DIR=$PWD/build/wasm bash native/compact.sh > "$OUT/compact.txt" 2>&1 || { tail -20 "$OUT/compact.txt"; return 1; }; cp build/wasm/raster.{wasm,mjs} dist/wasm/ && cp -r src/. dist/; }
case $PART in
[1-7]) node native/proofs/memory/prove.mjs --limit 900 --lines 12 --shard $PART/7;;
8) export KEEP=$(mktemp -d); fresh && bash scripts/one-cpu.sh bash scripts/test-native.sh codecs && npm run test:formats && OUT_DIR=$BUILD_DIR/counted COUNT=1 bash scripts/one-cpu.sh bash native/compact.sh &&
   node native/test/passes.mjs $BUILD_DIR/counted/raster.mjs --files "$KEEP";;
*) bash epyc/run.sh;;
esac > "$OUT/all.txt" 2>&1; code=$?; tail -60 "$OUT/all.txt"; exit $code
) 2>&1 | tee "$OUT/log.txt"
code=${PIPESTATUS[0]}; echo "$code" > "$OUT/exit"; exit "$code"
