# The merge checks and the first look at the prototype, each on a machine of its own
export BUILD_DIR=$PWD/build/native OUT_DIR=$PWD/build/wasm LOG=/tmp
bad=0; try() { echo "## $*"; "$@" || { echo "## FAILED ($?): $*"; bad=1; }; }
module() { cp -r src/. dist/; bash .speed-jpeg/build.sh top || exit 1; mkdir -p build/wasm; cp build/top/wasm/raster.{wasm,mjs} dist/wasm/; cp build/top/wasm/raster.{wasm,mjs} build/wasm/; }
files="--file jpeg-lanes.h --file jpeg-reader.c --file jpeg-coefficients.h --file jpeg-steps.h"
case $PART in
1) module; bash .speed-jpeg/build.sh base || exit 1; node .speed-jpeg/fetch.mjs
   try node --test --test-concurrency=3 test/*.test.mjs > $OUT/js.txt 2>&1 & 
   WIDTHS=128,200,240,360,720,1000 try node --wasm-enforce-bounds-checks .speed-jpeg/compare.mjs build/base build/top; wait; grep -E '^(ℹ|#) (pass|fail)|^not ok|✖|FAILED' $OUT/js.txt | head -20; grep -qE '^(ℹ|#) fail 0' $OUT/js.txt || bad=1; exit $bad ;;
2) module; try bash scripts/one-cpu.sh bash native/test/simd.sh; try bash native/test/readers/run.sh results > $OUT/results.txt 2>&1; tail -1 $OUT/results.txt; exit $bad ;;
3) module; try bash native/test/readers/run.sh jpeg > $OUT/jpeg.txt 2>&1; tail -3 $OUT/jpeg.txt | cut -c1-300; exit $bad ;;
4|5|6|7) node native/proofs/memory/prove.mjs --limit 2500 --lines 25 $files --shard $((PART - 3))/4 ;;
8) PART=1 bash .speed-jpeg/job15.sh ;;
*) COLD=500 bash .speed-jpeg/job15.sh ;;
esac
