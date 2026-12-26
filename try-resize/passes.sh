# 4: a memory proof. 5 to 8: one picture again and again. 1: files of all C and format tests, and the bounds for loops from them. 2: all SIMD proofs. 3: the test of the resizer
source build/tools/env.sh >/dev/null 2>&1 || true
export BUILD_DIR=$PWD/build/native
case $PART in
1) export KEEP=$(mktemp -d)
   OUT_DIR=$PWD/build/wasm bash native/compact.sh > $OUT/build.txt 2>&1; cp build/wasm/raster.{wasm,mjs} dist/wasm/; cp -r src/. dist/
   (OUT_DIR=$BUILD_DIR/counted COUNT=1 bash native/compact.sh > $OUT/counted.txt 2>&1) &
   (bash scripts/one-cpu.sh bash scripts/test-native.sh codecs > $OUT/codecs.txt 2>&1; echo "C tests: exit $?"; tail -40 $OUT/codecs.txt) &
   (npm run test:formats > $OUT/formats.txt 2>&1; echo "formats: exit $?"; tail -5 $OUT/formats.txt) & wait
   node native/test/passes.mjs $BUILD_DIR/counted/raster.mjs --files "$KEEP" --rounds 3000 --write; echo "passes: exit $?"
   cp native/test/passes.txt $OUT/; git diff --stat;;
2) bash native/test/prove.sh;;
*) node native/proofs/memory/prove.mjs --also try-resize/known/memory --shard $((PART - 2))/4 --limit 1800 | grep -v 'as before'; exit ${PIPESTATUS[0]};;
esac
