# final-job.sh WIDTH SHARD SHARDS: bytes and times of all pictures
set -eo pipefail; lscpu | grep "Model name"
git fetch -q --depth 1 origin e2a0aa48e1cda08471c0712b27daaf7c7f3301fb; mkdir -p rig/next; git archive FETCH_HEAD native | tar x -C rig/next
bash rig/rigb.sh next rig/next/native; bash rig/rigb.sh same rig/next/native; bash rig/rigb.sh now native; for f in next same now; do node rig/mark.mjs rig/rig-$f.wasm $f; done
for k in 1 2 3; do node bench/fetch.mjs | tail -1 && break; sleep 20; done
sed -i "s/k0++ % step !== from/k0++ % (step * $3) !== $2 * step + from/" rig/prep.mjs
for k in 0 1 2 3; do node rig/prep.mjs $1 1 $k 4 & done; wait; cat raw-$1/list-?.txt | grep -v '^$' > raw-$1/list.txt; wc -l raw-$1/list.txt
CHECK=1 V=1 taskset -c 2 node --wasm-enforce-bounds-checks rig/rig.mjs raw-$1 -2 5 next=rig/rig-next.mjs same=rig/rig-same.mjs now=rig/rig-now.mjs > $OUT/all-$1-$2.txt
grep -E 'RIG|WRONG|BAD|CPU' $OUT/all-$1-$2.txt
