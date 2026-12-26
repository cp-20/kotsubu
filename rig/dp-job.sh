# dp-job.sh WIDTH SHARD SHARDS: bytes and times of all drawings and screens with the variants of stdin
set -eo pipefail; cat > rig/variants
git fetch -q --depth 1 origin e2a0aa48e1cda08471c0712b27daaf7c7f3301fb; mkdir -p rig/next; git archive FETCH_HEAD native | tar x -C rig/next
(bash rig/rigb.sh next rig/next/native; bash rig/knobs.sh < rig/variants) & for k in 1 2 3; do node bench/fetch.mjs | tail -1 && break; sleep 20; done
sed -i "s/k0++ % step !== from/k0++ % (step * $3) !== $2 * step + from/" rig/prep.mjs
for k in 0 1 2 3; do node rig/prep.mjs $1 1 $k 4 & done; wait; cat raw-$1/list-?.txt | grep -v '^$' > raw-$1/list.txt
GROUP=screens,drawings KIND=many V=1 taskset -c 2 node rig/rig.mjs raw-$1 -1 9 next=rig/rig-next.mjs $(cat rig/knobs.list) > $OUT/all-$1-$2.txt
sed 's/^#include "vp8l.h"/&\n#include <stdio.h>/;s/^	const int noisy = photo > 800;/&\n	printf("LOOK %zu %zu %zu %zu %zu %zu\\n", l.all, l.fresh, l.known, l.again, photo, drawing);/' native/vp8l-any.c > x.c; cp x.c native/vp8l-any.c; bash rig/rigb.sh look native
GROUP=screens,drawings KIND=many V=1 node rig/rig.mjs raw-$1 -1 1 look=rig/rig-look.mjs > $OUT/look-$1-$2.txt; grep CPU $OUT/*.txt
