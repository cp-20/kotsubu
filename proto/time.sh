#!/usr/bin/env bash
# On GitHub with -b: time.sh NAME=REV|here[:DEFINE=x,...]...: whole packages of these versions compared in turns, with a copy of the first one as a control.
# PART of PARTS takes every PARTS-th picture. WIDTHS, QUALITIES, EVERY.
set -euo pipefail
lscpu | grep "Model name"; root=$PWD
make() {
    local name=${1%%=*} rest=${1#*=}; local from=${rest%%:*} defines=; [[ $rest != *:* ]] || defines=${rest#*:}
    local w=$root/proto/w/$name; mkdir -p $w/b
    if [[ $from == here ]]; then cp -r native $w/; else mkdir -p $w; tar -xf proto/$from.tar -C $w; fi
    for d in ${defines//,/ }; do sed -i "1i #define ${d%%=*} ${d#*=}" $w/native/webp.c $w/native/webp-choice.c; done
    # A build folder of its own, because each build writes the font again
    mkdir -p $w/b/font; for x in $root/build/native/*; do [[ $x == */font ]] || ln -s $x $w/b/; done
    (cd $w && BUILD_DIR=$w/b OUT_DIR=$w/wasm EMCC_CORES=1 bash native/compact.sh > $w/log.txt 2>&1) || { echo "$name failed"; tail -15 $w/log.txt; return 1; }
    mkdir -p proto/packs; cp -r dist proto/packs/$name; cp -r src/. proto/packs/$name/; cp $w/wasm/raster.{wasm,mjs} proto/packs/$name/wasm/; node proto/mark.mjs proto/packs/$name/wasm/raster.wasm $name
}
(for try in 1 2 3 4 5 6; do node bench/fetch.mjs > /dev/null 2>&1 && break; sleep 20; done) & packs=()
for v in "$@" "control=${1#*=}"; do while [ $(jobs -rp | wc -l) -ge 4 ]; do sleep 1; done; make "$v" & packs+=(proto/packs/${v%%=*}); done; wait
if [[ ${RELEASED:-} ]]; then (mkdir -p proto/released && cd proto/released && npm pack --silent kotsubu@$RELEASED > /dev/null && tar -xf *.tgz); packs+=(proto/released/package/dist); fi
for p in "${packs[@]}"; do ls $p/wasm/raster.wasm > /dev/null; done
taskset -c 2 node --wasm-enforce-bounds-checks proto/time.mjs $OUT/time.json "${packs[@]}"
