set -e; [ $PART != 6 ] || { sed -i -z "s@there is no memory. \*/\nstatic int\nadd_piece@there is no memory.\n * Proof: separate */\nstatic int\nadd_piece@; s@\n\nint\nwrite_parts@\n\n/* Proof: separate */\nint\nwrite_parts@; s@as a block. \*/@as a block.\n * Proof: separate */@" native/deflate-parts.c; grep -c "Proof: separate" native/deflate-parts.c; }; export BUILD_DIR=$PWD/build/native ALL_THERE=1
use() { OUT_DIR=$PWD/build/wasm bash native/compact.sh > /dev/null; cp build/wasm/raster.{wasm,mjs} dist/wasm/; cp -r src/. dist/; }
case $PART in
1|6)  node native/proofs/memory/prove.mjs --file deflate-parts.c --jobs 1 --limit 1500 --lines 60 ;;
2)  sed -i -z 's#nothing\n##; s#there is no memory. \*/\nstatic int\nadd_piece#there is no memory.\n * Proof: z3 */\nstatic int\nadd_piece#; s#\n\nint\nwrite_parts#\n\n/* Proof: z3 */\nint\nwrite_parts#' native/deflate-parts.c; grep -c "Proof: z3" native/deflate-parts.c; node native/proofs/memory/prove.mjs --file deflate-parts.c --jobs 1 --limit 1500 --lines 30 ;;
3)  MEMORY=13 node native/proofs/memory/check-writers.mjs add_piece next_piece write_part sum_of_uses; for s in 51 52 53; do taskset -c $((s - 51)) bash native/test/run.sh png-writer 1500 $s & done; wait ;;
4)  for k in 1 2 3 4; do node bench/fetch.mjs > /dev/null 2>&1 && break; sleep 20; done
    mkdir -p proto/prev; cp -r native proto/prev/native; cp proto/parts-old.c proto/prev/native/deflate-parts.c
    for v in prev new; do cp -r dist dist-$v; [ $v = prev ] && from=proto/prev/native || from=native; OUT_DIR=$PWD/build/wasm-$v bash $from/compact.sh > /dev/null; cp build/wasm-$v/raster.{wasm,mjs} dist-$v/wasm/; cp -r src/. dist-$v/; done
    cmp dist-prev/wasm/raster.wasm dist-new/wasm/raster.wasm > /dev/null && echo "The builds are the same?"
    for k in 0 1 2 3; do OUT_FILE=$OUT/same$k.json SHARD=$k/4 MS=1 node proto/whole.mjs 128,360,1000 dist-prev dist-new > /dev/null & done; wait
    node -e 'let n=0,d=0;for(const k of [0,1,2,3])for(const r of JSON.parse(require("fs").readFileSync(process.env.OUT+"/same"+k+".json")).rows){n++;d+=r.size[0]!==r.size[1]}console.log(n+" results, "+d+" with another size")' ;;
5)  export KEEP=$PWD/../keep; mkdir -p $KEEP; use; bash native/test/references.sh > /dev/null 2>&1 || true
    (taskset -c 0 bash native/test/run.sh > $OUT/codecs.log 2>&1; echo "codecs $?") & (taskset -c 1-3 npm run test:formats > $OUT/formats.log 2>&1; echo "formats $?" | tee -a $OUT/formats.log) & wait
    COUNT=1 OUT_DIR=$BUILD_DIR/counted bash native/compact.sh > /dev/null
    node native/test/passes.mjs $BUILD_DIR/counted/raster.mjs --files $KEEP --rounds 3000 --write 2>&1 | tail -20 || true; cp native/test/passes.txt $OUT/; node native/test/passes.mjs $BUILD_DIR/counted/raster.mjs --files $KEEP 2>&1 | tail -4 ;;
esac
