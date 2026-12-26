export BUILD_DIR=$PWD/build/native OUT_DIR=$PWD/build/wasm LOG=/tmp
bad=0; try() { echo "## $*"; "$@" || { echo "## FAILED ($?): $*"; bad=1; }; }
case $PART in
1) cp -r src/. dist/; node .speed-jpeg/fetch.mjs & bash .speed-jpeg/build.sh base top || exit 1; wait; cp build/top/wasm/raster.{wasm,mjs} dist/wasm/
   (node --test --test-concurrency=2 test/*.test.mjs > $OUT/js.txt 2>&1) & WIDTHS=128,200,240,360,720,1000 try node --wasm-enforce-bounds-checks .speed-jpeg/compare.mjs build/base build/top; wait
   grep -E '^(ℹ|#) (pass|fail)|^not ok|✖' $OUT/js.txt | head; grep -qE '^(ℹ|#) fail 0' $OUT/js.txt || bad=1; exit $bad ;;
2) for i in "0 jpeg 300 1226" "1 jpeg 300 8" "2 tiff" "3 samples"; do set -- $i; (taskset -c $1 bash native/test/run.sh ${@:2} > $OUT/c$1.txt 2>&1 || echo "## FAILED: $i"; tail -1 $OUT/c$1.txt | cut -c1-200) & done; wait; ! grep -q '## FAILED' $OUT/log.txt ;;
3) L='if (__builtin_expect(value != (int8_t) value, 0))'; for s in 1 2 3 4; do taskset -c $((s - 1)) bash .speed-jpeg/plant2.sh "no large values" $s "$L" 'if (0)' & done; wait
   taskset -c 0 bash .speed-jpeg/plant2.sh "one place off" 1 '*const at = last + 1 - passed;' '*const at = last - passed;' & taskset -c 1 bash .speed-jpeg/plant2.sh "only the first full lane" 1 'full; full &= full - 1)' 'full; full = 0)' & taskset -c 2 bash .speed-jpeg/plant2.sh "nothing" 1 '*const at = last + 1 - passed;' '*const at = last - passed + 1;' & wait ;;
4) node native/proofs/memory/prove.mjs --limit 2500 --lines 25 --file jpeg-lanes.h; e=$?; node native/proofs/memory/prove.mjs --missing || e=1; exit $e ;;
5) SANITIZE=1 OUT_DIR=$BUILD_DIR/sanitized bash native/compact.sh > $OUT/s.txt 2>&1; try node native/test/module.mjs $BUILD_DIR/sanitized/raster.mjs & (COUNT=1 OUT_DIR=$BUILD_DIR/counted BUILD_DIR=$BUILD_DIR bash native/compact.sh > $OUT/c.txt 2>&1); try node native/test/passes.mjs $BUILD_DIR/counted/raster.mjs; try node native/test/memory.mjs $BUILD_DIR/sanitized/raster.mjs; try node native/test/vectors.mjs; wait; ! grep -q '## FAILED' $OUT/log.txt ;;
*) export BASE=base; cp -r src/. dist/; bash .speed-jpeg/duels.sh 3 top ;;
esac
