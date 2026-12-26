export BUILD_DIR=$PWD/build/native OUT_DIR=$PWD/build/wasm
case $PART in
1) taskset -c 0 bash native/test/run.sh jpeg 250 1226 & a=$!; taskset -c 1 bash native/test/run.sh jpeg 250 77 & b=$!; taskset -c 2 bash native/test/run.sh tiff & c=$!; e=0; wait $a || e=1; wait $b || e=1; wait $c || e=1; exit $e ;;
2) goto-cc -DCBMC -DNDEBUG -std=gnu11 -include native/proofs/memory/wasm32.h -I native/proofs/memory -I native -I build/native/avif/prefix/include -I build/native/font -E native/jpeg-reader.c 2>&1 >/dev/null | head -30
   bash native/test/prove.sh twins ;;
esac
