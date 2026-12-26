set -eo pipefail; cat > rig/variants
git fetch -q --depth 1 origin e2a0aa48e1cda08471c0712b27daaf7c7f3301fb; mkdir -p rig/next; git archive FETCH_HEAD native | tar x -C rig/next
bash rig/rigb.sh next rig/next/native & node bench/fetch.mjs | tail -1; IDS=$1 node rig/prepfew.mjs ${2:-360} 1 0 1; mv raw-few/list-0.txt raw-few/list.txt; bash rig/knobs.sh < rig/variants; wait
for way in -2 -1; do CHECK=1 V=1 node --wasm-enforce-bounds-checks rig/rig.mjs raw-few $way 1 next=rig/rig-next.mjs $(cat rig/knobs.list) | cut -c1-260; done
