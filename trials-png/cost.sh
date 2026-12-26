# cost.sh: counters of today's loop, and of the loop with parts left out, for photos and the slow screenshots
lscpu | grep 'Model name'; P=$(ls /usr/lib/linux-tools/*/perf | sort | tail -1)
[ -d ../streams ] || node trials-png/streams.mjs ../streams; gcc -O2 -o build/stats trials-png/stats.c
node trials-png/ablate.mjs native/zlib-reader.c trials-png/noload.c noload; node trials-png/ablate.mjs native/zlib-reader.c trials-png/nostore.c nostore; node trials-png/ablate.mjs native/zlib-reader.c trials-png/chain.c nostore nocopy
[ -f build/inf/chain.cjs ] || bash trials-png/build.sh base noload nostore chain
ls ../streams/*.z | wc -l; build/stats ../streams/p*.z ../streams/s{018,043,099,081}*.z
N="taskset -c $(taskset -cp $$ | sed 's/.*: //') node --no-liftoff --wasm-enforce-bounds-checks trials-png/loop.mjs"; E=cycles:u,instructions:u,branch-misses:u,ld_blocks.store_forward:u,mem_load_retired.l1_miss:u
$P stat -e $E true 2>&1 | grep -E 'supported|counted'
for v in base noload nostore chain; do for g in p 's018|s043|s099' s081; do for n in 2 32; do for f in $(ls ../streams | grep -E "^($g).*\.z$"); do $P stat -x, -e $E $N $v $f $n 2>&1 >/dev/null; done | awk -F, -v n=$n '{s[$3]+=$1} END {for (k in s) print k, s[k]}' | sort > build/inf/c.$n; done
echo "$v $g $(paste -d' ' build/inf/c.2 build/inf/c.32 | awk '{printf "%s %.3fM  ", $1, ($4-$2)/3e7}')"; done; done
