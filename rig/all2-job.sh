# all-job.sh WIDTH < VARIANTS: bytes of all pictures; of single ones only those where the variants differ
set -eo pipefail; lscpu | grep "Model name"; cat > rig/variants
git fetch -q --depth 1 origin e2a0aa48e1cda08471c0712b27daaf7c7f3301fb; mkdir -p rig/next; git archive FETCH_HEAD native | tar x -C rig/next
bash rig/rigb.sh next rig/next/native; bash rig/knobs.sh < rig/variants
node bench/fetch.mjs | tail -1; for k in 0 1 2 3; do node rig/prep.mjs $1 1 $k 4 & done; wait; cat raw-$1/list-?.txt | grep -v '^$' | awk "NR % ${PARTS:-1} == ${PART:-1} - 1 || ${PARTS:-1} == 1" > raw-$1/list.txt
CHECK=1 V=1 node --wasm-enforce-bounds-checks rig/rig.mjs raw-$1 -2 ${ROUNDS:-1} next=rig/rig-next.mjs $(cat rig/knobs.list) > all.txt
grep -E 'RIG|WRONG|BAD|CPU' all.txt || true
node -e 'for (const l of require("fs").readFileSync("all.txt","utf8").split("\n")) { const p=l.split(" | "); if (p.length<4||/^RIG/.test(l)) continue; const s=p.slice(2).map(x=>+x.trim().split(" ")[1]); if (new Set(s).size>1 && /drawings|screens/.test(l)) console.log(l.slice(0,260)); }'
