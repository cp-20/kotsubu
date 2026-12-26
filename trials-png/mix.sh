export BUILD_DIR=$PWD/build/native; mkdir -p $OUT
P="node native/proofs/memory/prove.mjs --lines 14"
case $PART in
1) $P --jobs 1 png_strides complete_rows; echo "complete $?";;
2) $P --jobs 2 decode_four; echo "four $?"; (cd native/proofs && lake build Spec.PngReading Spec.PngRing 2>&1 | tail -2); node native/proofs/memory/lean.mjs; echo "generated $?"; node native/proofs/memory/prove.mjs --missing; echo "missing $?"; taskset -c 1 node native/test/vectors.mjs; echo "vectors $?";;
3) bash native/test/references.sh > /dev/null 2>&1; OUT_DIR=$PWD/build/wasm bash native/compact.sh > $OUT/compact.txt 2>&1; cp build/wasm/raster.{wasm,mjs} dist/wasm/ && cp -r src/. dist/; bash native/test/readers/run.sh png 2>&1 | grep -v INFO | tail -4; node --test test/*.test.mjs 2>&1 | tail -9;;
esac
