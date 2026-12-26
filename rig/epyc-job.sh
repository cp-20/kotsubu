# epyc-job.sh WIDTH PART PARTS: bytes and times of the writers of 0.3.0 and of this tree on the pixels that Kotsubu makes of all public pictures
set -eo pipefail; npm ci > /dev/null 2>&1; (cd rig; npm pack kotsubu@0.3.0 > /dev/null 2>&1; tar xzf kotsubu-0.3.0.tgz)
bash rig/plainb.sh old rig/v030/native & bash rig/plainb.sh same rig/v030/native & bash rig/plainb.sh now native & for k in 1 2 3; do node bench/fetch.mjs | tail -1 && break; sleep 20; done; wait
export PICTURES=$PWD/bench/local/pictures; for k in 0 1 2 3; do node rig/real.mjs rig/package $1 $(($2 + $3 * k)) $(($3 * 4)) raw & done; wait
cat raw/list-*.txt | grep -v '^$' > raw/list.txt; wc -l raw/list.txt
V=1 taskset -c 2 node rig/rig.mjs raw -2 9 old=rig/rig-old.mjs same=rig/rig-same.mjs now=rig/rig-now.mjs > $OUT/epyc-$1-$2.txt; grep -E "CPU|RIG" $OUT/epyc-$1-$2.txt
