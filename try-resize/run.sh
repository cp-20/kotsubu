# run.sh "GROUPS" NAME... : build the versions (folders here), then compare them with base
set -euo pipefail
groups=$1; shift; names=base
for n in base "$@"; do [[ $n = base || $n = now ]] && from= || { from=try-resize/$n; names="$names $n"; }; bash try-resize/build.sh "$n" $from 2>&1 | grep -E "error|warning: " | head -20 & done; wait
for g in $groups; do GROUP=$g MS=${MS:-20} node --wasm-enforce-bounds-checks try-resize/bench.mjs ../resize/$g.json $names 2>&1 | tail -20; done
