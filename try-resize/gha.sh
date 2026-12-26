# On GitHub: gha.sh "GROUP=NAME,NAME ..." : all groups on this machine, if it has an EPYC processor. "same" is a copy of base, and shows the noise.
set -euo pipefail
list=$1; lscpu | grep "Model name"
lscpu | grep -q EPYC || { echo "no EPYC, so nothing is measured"; exit 0; }
source build/tools/env.sh >/dev/null 2>&1 || true
names=$(tr ' =' '\n\n' <<< "$list" | grep -v '^\(screens\|screens-webp\|photos\|photos-webp\|large\|icons-.*\)$' | tr ',' '\n' | sort -u)
for g in $(for x in $list; do g=${x%=*}; [[ $g = icons* ]] && echo drawings || echo $g; done | sort -u); do GROUP=$g node try-resize/fetch.mjs & done
for n in base $names; do bash try-resize/build.sh $n $([[ $n = base || $n = now ]] || echo try-resize/$n) > $OUT/build-$n.txt 2>&1 & done; wait
cp ../resize/base.mjs ../resize/same.mjs; cp ../resize/base.wasm ../resize/same.wasm; sed -i 's/base\.wasm/same.wasm/' ../resize/same.mjs
for n in base same $names; do node try-resize/mark.mjs ../resize/$n.wasm $n; done
for g in $list; do GROUP=${g%=*} MS=${MS:-40} taskset -c 2 node --wasm-enforce-bounds-checks try-resize/bench.mjs $OUT/${g%=*}.json base same $(tr ',' ' ' <<< "${g#*=}") > /dev/null; done
for x in "screens-webp 086 base now" "icons-webp-300 000 base now" "icons-png-300 000 base now"; do set -- $x; echo "-- $1 $2"; for n in $3 $4; do GROUP=$1 MS=200 IDS=$2 taskset -c 2 node --wasm-enforce-bounds-checks try-resize/prof.mjs $n 2>/dev/null || true; done; done > $OUT/hot.txt 2>/dev/null
