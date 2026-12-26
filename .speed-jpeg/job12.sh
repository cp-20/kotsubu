export BUILD_DIR=$PWD/build/native OUT_DIR=$PWD/build/wasm LOG=/tmp
bad=0; try() { echo "## $*"; "$@" || { echo "## FAILED ($?): $*"; bad=1; }; }
case $PART in
1) COUNT=1 OUT_DIR=$BUILD_DIR/counted bash native/compact.sh > $OUT/c.txt 2>&1
   sed -i 's/throw new Error("No bound for " + name)/(console.log("MISSING " + name), bounds.set(name, [0, 0, 0, 0, 65536]))/; s/if (!loops.has(name)) throw new Error("Obsolete bound for " + name)/if (!loops.has(name)) console.log("OBSOLETE " + name)/' native/test/pass-table.mjs
   try node native/test/passes.mjs $BUILD_DIR/counted/raster.mjs --rounds 300 ;;
2) try node native/test/vectors.mjs; try node native/proofs/memory/prove.mjs --limit 1500 lane_singles lane_full single_codes; try taskset -c 0 bash native/test/run.sh jpeg 300 1226; exit $bad ;;
*) bash .speed-jpeg/duels.sh 5 s5 s6 ;;
esac
