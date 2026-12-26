# 1: files of all C and format tests, and the bounds for loops from them. 2: package tests. 3: module tests. 4: all SIMD proofs. 5: why CBMC stops for add_animation(). 6 to 10: whole conversions on EPYC
source build/tools/env.sh >/dev/null 2>&1 || true
export BUILD_DIR=$PWD/build/native
case $PART in
1) export KEEP=$(mktemp -d)
   (OUT_DIR=$BUILD_DIR/counted COUNT=1 bash native/compact.sh > $OUT/counted.txt 2>&1) &
   bash native/test/references.sh > $OUT/references.txt 2>&1
   bash native/test/run.sh > $OUT/codecs.txt 2>&1; echo "C tests: exit $?"; tail -40 $OUT/codecs.txt
   npm run test:formats > $OUT/formats.txt 2>&1; echo "formats: exit $?"; tail -5 $OUT/formats.txt; wait
   node native/test/passes.mjs $BUILD_DIR/counted/raster.mjs --files "$KEEP" --rounds 3000 --write; echo "passes: exit $?"
   cp native/test/passes.txt $OUT/; git diff --stat;;
2) OUT_DIR=$PWD/build/wasm bash native/compact.sh > $OUT/build.txt 2>&1; cp build/wasm/raster.{wasm,mjs} dist/wasm/; cp -r src/. dist/
   npm test > $OUT/test.txt 2>&1; code=$?; grep -E "^(not ok|# (pass|fail))|✖|ℹ (pass|fail)" $OUT/test.txt | head -40; exit $code;;
3) (SANITIZE=1 OUT_DIR=$BUILD_DIR/sanitized bash native/compact.sh > $OUT/build.txt 2>&1; node native/test/module.mjs $BUILD_DIR/sanitized/raster.mjs | tail -5; echo "module: exit ${PIPESTATUS[0]}"; node native/test/memory.mjs $BUILD_DIR/sanitized/raster.mjs | tail -5; echo "memory: exit ${PIPESTATUS[0]}") &
   (node native/proofs/memory/prove.mjs --missing | tail -3; echo "missing: exit ${PIPESTATUS[0]}"; bash native/test/run.sh resize 1500 | tail -3; echo "resize: exit ${PIPESTATUS[0]}"; bash scripts/one-cpu.sh bash native/test/simd.sh | tail -3; echo "simd: exit ${PIPESTATUS[0]}") & wait;;
4) bash native/test/prove.sh;;
5) P="node native/proofs/memory/prove.mjs --memory 13 --jobs 1 --limit 1500"; $P add_animation
   d=$(ls -d build/native/memory/add_animation*); ls -la $d; cd $d; (cbmc b.goto > /tmp/x 2> /tmp/y; echo "cbmc: exit $?"; tail -5 /tmp/x; tail -5 /tmp/y); cd - >/dev/null
   sed -i 's|^/\* Draw all frames, and append them to the movie. \*/|/* Draw all frames, and append them to the movie. Proof: separate */|' native/complete/codec.c; git diff --stat; $P add_animation
   tar -xf try-resize/old.tar; rm -f native/strips.[ch] native/finish.h; echo "without my changes"; $P add_animation;;
*) case $((PART % 2)) in 0) bash try-resize/whole.sh "screens screens-webp drawings photos-webp";; 1) bash try-resize/whole.sh "photos large recordings screens-webp";; esac;;
esac
