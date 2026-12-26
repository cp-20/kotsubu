#!/usr/bin/env bash
set -euo pipefail
export BUILD_DIR=$PWD/build/native OUT_DIR=$PWD/build/wasm ANY_CPUS=1
export EMCC_CORES=4 BINARYEN_CORES=4 LEAN_NUM_THREADS=4
mkdir -p build/hunt
cc -std=c11 -O2 -Wall -Wextra -Werror hunt-writers/reference.c -o build/hunt/reference -lwebp -lwebpdemux -lwebpmux -lpng -ljpeg
for f in webpmux webpinfo; do ln -sf "$(command -v "$f")" build/hunt/"$f"; done
webpinfo -version
pngcheck -h 2>&1 | head -2 || :
djpeg -version
ffmpeg -version | sed -n '1p'
node -e 'const v=require("sharp").versions;console.log("vips",v.vips,"webp",v.webp,"png",v.png)'
if test "$PART" -ne 3 || test "$PARTS" -eq 3; then
    bash native/compact.sh
    # The build artifact omits the source archives for HEIC. Only the raster module changes.
    cp build/wasm/raster.{wasm,mjs} dist/wasm/
    cmp dist/lite-node.mjs src/lite-node.mjs
    wc -c dist/wasm/raster.wasm
fi
export EMCC_CORES=1 BINARYEN_CORES=1
status=0
jobs=()
descriptions=()
launch() {
    local name=$1
    shift
    "$@" > "$OUT/$name.txt" 2>&1 &
    jobs+=($!)
    descriptions+=("$name")
}
collect() {
    for i in "${!jobs[@]}"; do
        local name=${descriptions[i]}
        if wait "${jobs[i]}"; then
            echo "PASS $name"
            tail -10 "$OUT/$name.txt" | cut -c1-250
        else
            echo "FAIL $name"
            tail -25 "$OUT/$name.txt" | cut -c1-250
            status=1
        fi
    done
    jobs=()
    descriptions=()
}
native_checks() {
    local name
    for name in "$@"; do
        echo "$name"
        bash native/test/run.sh "$name" || return 1
    done
}
if [[ "$PART" == 3 && "$PARTS" == 3 ]]; then PART=4; fi
case "$PART" in
1)
    for name in smoke every profile blocks; do launch "$name" node hunt-writers/stills.mjs "$name" tool; done
    collect
    launch large node hunt-writers/stills.mjs large tool
    launch chart node hunt-writers/quality.mjs chart
    collect
    for f in metrics visual; do [[ ! -d build/hunt/$f ]] || cp -r build/hunt/$f "$OUT"; done
    ;;
2)
    for name in edges cache partial profile; do launch "$name" node hunt-writers/animations.mjs "$name" tool; done
    collect
    for name in gif scaled; do launch "$name" node hunt-writers/animations.mjs "$name" 128 tool; done
    launch tiny node hunt-writers/animations.mjs tiny tool
    collect
    if test -s build/hunt/anim/tiny-4-0-webp-100.webp; then
        webpinfo -diag -summary build/hunt/anim/tiny-4-0-webp-100.webp > "$OUT/first-frame.txt" 2>&1
        cp build/hunt/anim/tiny-4-0-webp-100.webp "$OUT/"
    fi
    ;;
3)
    launch video native_checks lossy unseen output
    launch still native_checks lossless png-writer
    launch photo native_checks jpeg-writer planes weights
    launch size native_checks resize shrink gif-planes
    collect
    ;;
4)
    launch js node --test --test-concurrency=1 --test-reporter=tap test/{api,animations,hidden-colors,valid,leftovers}.test.mjs
    launch lean bash native/test/readers/run.sh judge
    collect
    launch strict node native/test/readers/results.mjs 6000 745129
    if [[ -s build/readers/judge/parts.mjs ]]; then
        launch judge node native/test/readers/judge.mjs 1000 248136
    fi
    collect
    ;;
esac
if [[ "$status" == 1 ]]; then
    for f in build/hunt/{bad,output-*,wrong-*,src-*}; do [[ ! -f "$f" ]] || cp "$f" "$OUT"; done
fi
exit "$status"
