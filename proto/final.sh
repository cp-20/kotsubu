# On GitHub, 10 parts: everything for the final code
set -e; lscpu | grep "Model name"; export BUILD_DIR=$PWD/build/native ALL_THERE=1
use() { OUT_DIR=$PWD/build/wasm bash native/compact.sh > /dev/null; cp build/wasm/raster.{wasm,mjs} dist/wasm/; cp -r src/. dist/; }
FILES="--file deflate-parts.c --file deflate-paths.c --file deflate.c --file deflate-blocks.c --file png-writer.c"
case $PART in
1)  export KEEP=$PWD/../keep; mkdir -p $KEEP; use; bash native/test/references.sh > /dev/null 2>&1 || true
    (bash native/test/run.sh > $OUT/codecs.log 2>&1; echo "codecs $?") & (npm run test:formats > $OUT/formats.log 2>&1; echo "formats $?") & wait
    COUNT=1 OUT_DIR=$BUILD_DIR/counted bash native/compact.sh > /dev/null
    node native/test/passes.mjs $BUILD_DIR/counted/raster.mjs --files $KEEP > $OUT/check.log 2>&1 || tail -c 3000 $OUT/check.log
    node native/test/passes.mjs $BUILD_DIR/counted/raster.mjs --files $KEEP --rounds 3000 --write 2>&1 | tail -20; cp native/test/passes.txt $OUT/; tail -5 $OUT/codecs.log $OUT/formats.log ;;
2)  use; node native/test/vectors.mjs; bash native/proofs/check.sh && echo "Lean is right"; node native/proofs/memory/prove.mjs --missing | tail -8
    SANITIZE=1 OUT_DIR=$BUILD_DIR/sanitized bash native/compact.sh > /dev/null; node native/test/module.mjs $BUILD_DIR/sanitized/raster.mjs 2>&1 | tail -5; node native/test/memory.mjs $BUILD_DIR/sanitized/raster.mjs 2>&1 | tail -15; npm test 2>&1 | grep -E "^(not ok|# |✖|ℹ)|failed" | tail -40 ;;
3)  use; bash native/test/references.sh > /dev/null 2>&1; (cd native/proofs && lake build show judge > /dev/null 2>&1) || true
    bash native/test/readers/run.sh results png 2>&1 | tail -12; node native/test/readers/results.mjs 6000 11 2>&1 | tail -5; bash native/test/readers/run.sh judge 2>&1 | tail -12 ;;
4)  bash native/test/simd.sh; bash native/test/prove.sh $(grep -ohE "function\* (png|deflate)_[a-z0-9_]+" native/test/formulas.mjs | sed 's/function\* //' | sort -u | tr '\n' ' ') 2>&1 | tail -25
    for s in 21 22 23; do taskset -c $((s - 21)) bash native/test/run.sh png-writer 1500 $s & done; bash native/test/run.sh png-models 800 4; wait ;;
5|6) node native/proofs/memory/prove.mjs $FILES --shard $((PART - 4))/2 --limit 1500 --lines 60 ;;
*)  for i in 1 2 3 4; do node bench/fetch.mjs > /dev/null 2>&1 && break; sleep 20; done
    for v in old new; do cp -r dist dist-$v; [ $v = old ] && from=proto/base/native || from=native; OUT_DIR=$PWD/build/wasm-$v bash $from/compact.sh > /dev/null; cp build/wasm-$v/raster.{wasm,mjs} dist-$v/wasm/; cp -r src/. dist-$v/; done
    cp -r dist-old dist-control; for v in old new control; do node proto/mark.mjs dist-$v/wasm/raster.wasm $v; done
    OUT_FILE=$OUT/whole.json SHARD=$((PART - 7))/4 MS=80 taskset -c 1 node proto/whole.mjs 128,360,1000 dist-old dist-control dist-new | tail -3
    if [ $PART = 7 ]; then taskset -c 1 node proto/extra.mjs dist-old dist-new; fi ;;
esac
