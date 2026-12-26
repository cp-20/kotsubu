# On GitHub, EPYC only: hot.sh GROUP "ID ..." NAME...: single pictures by function
set -euo pipefail
lscpu | grep "Model name"; lscpu | grep -q EPYC || exit 0
export GROUP=$1 MS=250; ids=$2; shift 2
node try-resize/fetch.mjs & for n in "$@"; do bash try-resize/build.sh $n $([ $n = base ] || echo try-resize/$n) > $OUT/build-$n.txt 2>&1 & done; wait
for i in $ids; do echo "-- $i"; for n in "$@"; do IDS=$i taskset -c 2 node --wasm-enforce-bounds-checks try-resize/prof.mjs $n 2>/dev/null || true; done; done
