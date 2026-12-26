export BUILD_DIR=$PWD/build/native OUT_DIR=$PWD/build/wasm LOG=/tmp
bad=0; try() { echo "## $*"; "$@" || { echo "## FAILED ($?): $*"; bad=1; }; }
case $PART in
1|2|3|4) node native/proofs/memory/prove.mjs --limit 1700 --lines 25 $(tr ' ' '\n' < .speed-jpeg/open.txt | grep . | awk "NR % 4 == $PART % 4") ;;
5) try node native/proofs/memory/prove.mjs --missing; try node --test native/proofs/memory/slice.test.mjs > $OUT/slice.txt; bash .speed-jpeg/build.sh final2; cp build/final2/wasm/raster.{wasm,mjs} dist/wasm/ build/wasm/ 2>/dev/null || { cp build/final2/wasm/raster.{wasm,mjs} dist/wasm/; cp build/final2/wasm/raster.{wasm,mjs} build/wasm/; }
   try bash native/test/readers/run.sh jpeg; try bash native/test/readers/run.sh judge; exit $bad ;;
*) bash .speed-jpeg/duels.sh 4 final2 fewtag long short; IDS=large/017,large/049 GROUP=large true ;;
esac
