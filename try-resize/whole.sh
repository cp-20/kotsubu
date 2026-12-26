# On GitHub: whole conversions with the old and the new package and a copy of the old one in turns. whole.sh "GROUP …"
set -uo pipefail
lscpu | grep "Model name"; lscpu | grep -q EPYC || { echo "no EPYC, so nothing is measured"; exit 0; }
source build/tools/env.sh >/dev/null 2>&1 || true
export BUILD_DIR=$PWD/build/native
rm -rf ../old && mkdir ../old && tar -xf try-resize/old.tar -C ../old # the base: f7db40fa
(OUT_DIR=$PWD/../old/wasm bash ../old/native/compact.sh > $OUT/old.txt 2>&1) & (OUT_DIR=$PWD/../new-wasm bash native/compact.sh > $OUT/new.txt 2>&1) &
for g in $1; do GROUP=$g EVERY=${EVERY:-1} node try-resize/fetch.mjs > $OUT/fetch-$g.txt 2>&1 & done; wait
[ -e ../old/wasm/raster.wasm ] && [ -e ../new-wasm/raster.wasm ] || { tail -5 $OUT/old.txt $OUT/new.txt; exit 1; }
for n in old same new; do cp -r dist ../$n-package; s=../old/src w=../old/wasm; [ $n = new ] && s=src w=../new-wasm; cp -r $s/. ../$n-package/; cp $w/raster.{wasm,mjs} ../$n-package/wasm/; ln -sfn "$PWD/node_modules" ../node_modules; node try-resize/mark.mjs ../$n-package/wasm/raster.wasm $n; done
if [ -n "${AGAIN:-}" ]; then
    for r in 1 2 3; do for order in "old same new" "new old same" "same new old"; do set -- $order; for id in $AGAIN; do taskset -c 0 node --wasm-enforce-bounds-checks try-resize/again.mjs $id ../$1-package ../$2-package ../$3-package; done; done; done
    exit
fi
i=0; for g in $1; do i=$((i+1)); GROUP=$g taskset -c $((i % 2 * 2)) node --wasm-enforce-bounds-checks try-resize/together.mjs $OUT/$g.json ../old-package ../same-package ../new-package > $OUT/$g.txt 2>&1 & [ $((i % 2)) = 0 ] && wait; done; wait
tail -n 30 $OUT/*.txt | cut -c1-400
