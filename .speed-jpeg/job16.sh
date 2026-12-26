export BUILD_DIR=$PWD/build/native OUT_DIR=$PWD/build/wasm LOG=/tmp
bad=0; try() { echo "## $*"; "$@" || { echo "## FAILED ($?): $*"; bad=1; }; }
cp -r src/. dist/
case $PART in
1) bash .speed-jpeg/build.sh base top || exit 1; cp build/top/wasm/raster.{wasm,mjs} dist/wasm/; mkdir -p build/wasm; cp build/top/wasm/raster.{wasm,mjs} build/wasm/; node .speed-jpeg/fetch.mjs
   WIDTHS=128,200,240,360,720,1000 try node --wasm-enforce-bounds-checks .speed-jpeg/compare.mjs build/base build/top
   try node --test --test-concurrency=3 test/*.test.mjs > $OUT/js.txt 2>&1; grep -E '^(ℹ|#) (pass|fail)|^not ok|✖' $OUT/js.txt | head -20
   try bash native/test/readers/run.sh jpeg > $OUT/jpeg.txt 2>&1; tail -2 $OUT/jpeg.txt | cut -c1-300; try bash native/test/readers/run.sh results > $OUT/results.txt 2>&1; tail -1 $OUT/results.txt; exit $bad ;;
2) SANITIZE=1 OUT_DIR=$BUILD_DIR/sanitized bash native/compact.sh > $OUT/s.txt 2>&1; try node native/test/module.mjs $BUILD_DIR/sanitized/raster.mjs; try node native/test/memory.mjs $BUILD_DIR/sanitized/raster.mjs
   COUNT=1 OUT_DIR=$BUILD_DIR/counted bash native/compact.sh > $OUT/c.txt 2>&1
   sed -i 's/^console.log(`passes: /for (const name of compiled) if (name.startsWith("jpeg-lanes.h") \&\& !runs.has(name)) console.log("never runs here: " + name);\n&/' native/test/passes.mjs; try node native/test/passes.mjs $BUILD_DIR/counted/raster.mjs; exit $bad ;;
3) try node native/test/vectors.mjs; try node native/proofs/memory/prove.mjs --missing; try bash native/test/simd.sh; try bash native/test/prove.sh twins; exit $bad ;;
esac
