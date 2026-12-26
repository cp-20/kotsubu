# turns-job.sh: times of rig/s/*.c in the place of vp8l-any.c against ee.c, on all drawings and screens at 360 px, in many processes
set -eo pipefail; npm ci > /dev/null 2>&1; (cd rig; npm pack kotsubu@0.3.0 > /dev/null 2>&1; tar xzf kotsubu-0.3.0.tgz)
cp rig/s/ee.c rig/s/same.c; for f in rig/s/*.c; do n=$(basename $f .c); (cp -r native rig/s-$n; cp $f rig/s-$n/vp8l-any.c; bash rig/plainb.sh $n rig/s-$n) & done; for k in 1 2 3 4; do node bench/fetch.mjs | tail -1 && break; sleep 20; done; wait
sed -i 's/\["photos", "large", "screens", "drawings"\]/["screens", "drawings"]/' rig/real.mjs
export PICTURES=$PWD/bench/local/pictures; for k in 0 1 2 3; do node rig/real.mjs rig/package 360 $k 4 raw > /dev/null 2>&1 & done; wait
cat raw/list-*.txt | grep -v '^$' > raw/list.txt; L=; for f in rig/s/*.c; do n=$(basename $f .c); L="$L $n=rig/rig-$n.mjs"; done
for k in $(seq 12); do taskset -c 2 node rig/turns.mjs raw 6 $((PART * 100 + k)) $L; done | tee $OUT/turns.txt
