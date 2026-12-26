# ways-job.sh "WIDTH IDS"...: sizes of chosen pictures in all ways, with the variants from stdin
set -eo pipefail; cat > rig/variants
git fetch -q --depth 1 origin e2a0aa48e1cda08471c0712b27daaf7c7f3301fb; mkdir -p rig/next; git archive FETCH_HEAD native | tar x -C rig/next
bash rig/rigb.sh next rig/next/native & (node bench/fetch.mjs || node bench/fetch.mjs) | tail -1; bash rig/knobs.sh < rig/variants; wait
for set in "$@"; do IDS=${set#* } node rig/prepfew.mjs ${set% *} 1 0 1; mv raw-few/list-0.txt raw-few/list.txt
for way in ${WAYS:--2 -1 0 1 3 4}; do echo "way $way"; CHECK=1 V=1 node --wasm-enforce-bounds-checks rig/rig.mjs raw-few $way 1 next=rig/rig-next.mjs $(cat rig/knobs.list) | grep -v -e RIG -e CPU | cut -c1-290; done; done
