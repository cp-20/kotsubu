set -uo pipefail
export OUT=$PWD/out; mkdir -p "$OUT"
(
export BUILD_DIR=$PWD/build/native
prove="node native/proofs/memory/prove.mjs --limit 2400 --lines 14"
module() { OUT_DIR=$PWD/build/wasm bash native/compact.sh 2>&1 | grep -A5 error: ; cp build/wasm/raster.{wasm,mjs} dist/wasm/; cp -r src/. dist/; }
readers() { module; bash native/test/readers/run.sh "$@" 2>&1 | grep -v "warning\|Hint\|Note\|apply\|^ *$\|^  " | cut -c1-600 | tail -25; }
case $PART in
1) bash native/test/prove.sh "shrink_marks(0, 0, 8, 2, 23)" "shrink_marks(17, 1, 2, 1, 23)" "shrink_marks(5, 2, 2, 1, 4)" "shrink_marks(18, 2, 1, 1, 23)" 2>&1 | tail -6 ;;
2) bash native/test/prove.sh "shrink_marks(8, 2, 8, 1, 284)" "shrink_marks(6, 0, 4, 1, 4)" "shrink_marks(0, 0, 0, 3, 4)" "shrink_marks(0, 0, 0, 0, 4)" 2>&1 | tail -6 ;;
3) bash native/test/prove.sh "shrink_marks(0, 0, 19, 3, 4, 47)" "shrink_marks(0, 0, 19, 3, 4, 47, 1)" 2>&1 | tail -6; bash native/test/prove.sh webp_changed 2>&1 | tail -6; node native/test/vectors.mjs --write; cp docs/simd.md $OUT/; $prove vp8l_drawing vp8l_any choose_way write_chosen try_both write_smaller mark_update spread_tints update_group update_rest code_exact add_exact add_chunk | grep -v "^proven" ;;
4) i=0; for t in shrink lossless webp memory; do taskset -c $i bash native/test/run.sh $t > $OUT/$t.txt 2>&1 & i=$((i+1)); done; wait; tail -n 12 $OUT/*.txt ;;
5) (cd native/proofs && lake build 2>&1 | grep "error" -A8 | tail -12); readers judge ;;
6) readers results trails ;;
7) COUNT=1 OUT_DIR="$BUILD_DIR/counted" bash native/compact.sh 2>&1 | grep -A5 error:
   sed -i "s/if (missing.length .. obsolete.length)/for (const name of missing) { console.log('MISSING', name); bounds.set(name, [0, 0, 1, 0, 65536]); } if (obsolete.length)/" native/test/pass-table.mjs; grep -c MISSING native/test/pass-table.mjs
   node native/test/passes.mjs "$BUILD_DIR/counted/raster.mjs" --rounds 2500 2>&1 | cut -c1-300 | tail -40 ;;
8) module; node --test --test-concurrency=4 test/*.test.mjs 2>&1 | grep -A20 "^✖\|^ℹ \(pass\|fail\)" | cut -c1-300 | tail -90 ;;
*) $prove --file webp.c --file shrink.c --file gif-planes.c --file complete/codec.c --shard $((PART-8))/$((PARTS-8)) | grep -v "^proven" ;;
esac
) 2>&1 | tee "$OUT/log.txt"
code=${PIPESTATUS[0]}; echo "$code" > "$OUT/exit"; exit "$code"
