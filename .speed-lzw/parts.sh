# On GitHub: parts.sh NAME...: the versions .speed-lzw/v/NAME.h in turns, only the reader
set -euo pipefail; lscpu | grep -E "Model name|L1d|L2 "; source build/tools/env.sh > /dev/null 2>&1 || true
D=$PWD/.speed-lzw/out; mkdir -p $D; node .speed-lzw/get.mjs & 
for v in "$@"; do while [ $(jobs -rp | wc -l) -ge 5 ]; do sleep .2; done; { bash .speed-lzw/build-c.sh $D/$v .speed-lzw/bench.c -Inative "-DREADER=\"$PWD/.speed-lzw/v/$v.h\"" ${FLAGS:-}; node .speed-lzw/mark.mjs $D/$v.wasm $v; } & done; wait
R=$(ls -d bench/local/pictures/recordings)
if [ -n "${COUNT:-}" ]; then gcc -O2 -w -o $D/count .speed-lzw/count.c; $D/count $R/*.gif | tee $OUT/count.txt; fi
taskset -c 2 node --wasm-enforce-bounds-checks .speed-lzw/bench.mjs $D $R $OUT/bench.json "$@"
[ -f .speed-lzw/codes.json ] && node .speed-lzw/show.mjs $OUT/bench.json || true
