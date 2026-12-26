# rig-job.sh WIDTH EVERY 'RUNS' < VARIANTS: a run is KIND:GROUPS:WAY:ROUNDS
set -eo pipefail; lscpu | grep "Model name"; cat > rig/variants
git fetch -q --depth 1 origin e2a0aa48e1cda08471c0712b27daaf7c7f3301fb; mkdir -p rig/next; git archive FETCH_HEAD native | tar x -C rig/next
bash rig/rigb.sh next rig/next/native; bash rig/rigb.sh same rig/next/native; bash rig/knobs.sh < rig/variants
for f in rig/rig-*.wasm; do node rig/mark.mjs $f $(basename $f .wasm); done
node bench/fetch.mjs | tail -1; for k in 0 1 2 3; do node rig/prep.mjs $1 $2 $k 4 & done; wait; cat raw-$1/list-?.txt > raw-$1/list.txt
for r in $3; do IFS=: read -r kind groups way rounds <<< "$r"; echo "== $r"; CHECK=1 KIND=$kind GROUP=$groups taskset -c 2 node --wasm-enforce-bounds-checks rig/rig.mjs raw-$1 $way $rounds next=rig/rig-next.mjs same=rig/rig-same.mjs $(cat rig/knobs.list); done
if [ -n "${PROF:-}" ]; then
	node rig/stats.mjs || true
	bash rig/rigb.sh prof native "" --profiling-funcs; bash rig/rigb.sh nprof rig/next/native "" --profiling-funcs
	for q in many:0 palette:-2; do for k in nprof prof; do rm -rf cp; mkdir cp; echo "== profile $k $q"; KIND=${q%:*} GROUP=drawings,screens taskset -c 2 node --cpu-prof --cpu-prof-interval 200 --cpu-prof-dir cp rig/rig.mjs raw-$1 ${q#*:} 40 x=rig/rig-$k.mjs; node rig/prof.mjs cp; done; done
fi
