# proto-job.sh WIDTH SHARD SHARDS: bytes of all pictures with the variants of rig/proto.c from stdin
set -eo pipefail; cat > rig/variants
git fetch -q --depth 1 origin e2a0aa48e1cda08471c0712b27daaf7c7f3301fb; mkdir -p rig/next; git archive FETCH_HEAD native | tar x -C rig/next
[ ! -f rig/proto.c ] || cp rig/proto.c native/vp8l-any.c
(bash rig/rigb.sh next rig/next/native; bash rig/knobs.sh < rig/variants) & for k in 1 2 3; do node bench/fetch.mjs | tail -1 && break; sleep 20; done
sed -i "s/k0++ % step !== from/k0++ % (step * $3) !== $2 * step + from/" rig/prep.mjs
for k in 0 1 2 3; do node rig/prep.mjs $1 1 $k 4 & done; wait; cat raw-$1/list-?.txt | grep -v '^$' > raw-$1/list.txt; wc -l raw-$1/list.txt
CHECK=1 V=1 node rig/rig.mjs raw-$1 -2 1 next=rig/rig-next.mjs $(cat rig/knobs.list) > $OUT/all-$1-$2.txt; [ $1 != 360 ] || node rig/strip.mjs $(cat rig/knobs.list) | tee $OUT/strip.txt
grep -E 'WRONG|BAD|CPU' $OUT/all-$1-$2.txt | head
