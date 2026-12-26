set -uo pipefail
export OUT=$PWD/out; mkdir -p "$OUT"
(
export BUILD_DIR=$PWD/build/native
P="node native/proofs/memory/prove.mjs --limit 2400"
case $PART in
[1-7]) export PART=$(((PART - 1) % 4 + 1)) PARTS=4 WIDTHS=128,360,1000 QUALITIES=80,90 MOST=100 RELEASED=0.3.0; bash proto/time.sh old=old l250=l250 || exit 1;;
8) source build/tools/env.sh > /dev/null 2>&1 || true; OUT_DIR=$PWD/build/wasm bash native/compact.sh > $OUT/build.log 2>&1 || { tail -20 $OUT/build.log; exit 1; }; cp build/wasm/raster.{wasm,mjs} dist/wasm/; cp -r src/. dist/
  for t in $(cd test; ls *.test.mjs | sed "s,.test.mjs,,"); do echo "== $t"; timeout 900 node --test --test-reporter=tap test/$t.test.mjs > $OUT/$t.log 2>&1 || bad=1; grep -E "^not ok|error:|^# (pass|fail)" $OUT/$t.log | head -60; done
  COUNT=1 OUT_DIR=$BUILD_DIR/counted bash native/compact.sh > $OUT/counted.log 2>&1 || tail -20 $OUT/counted.log
  timeout 2400 node native/test/passes.mjs $BUILD_DIR/counted/raster.mjs --rounds 1500 --write 2>&1 | tail -15; cp native/test/passes.txt $OUT/passes.txt; exit ${bad:-0};;
9) bash native/test/prove.sh ways 2>&1 | tail -30; exit ${PIPESTATUS[0]};;
10) $P --jobs 1 --memory 14 --file webp-choice.c --file webp.c --file codecs.c --file complete/codec.c || bad=1; node native/proofs/memory/prove.mjs --missing | tail -5; exit ${bad:-0};;
esac
) 2>&1 | tee "$OUT/log.txt"
code=${PIPESTATUS[0]}; echo "$code" > "$OUT/exit"; exit "$code"
