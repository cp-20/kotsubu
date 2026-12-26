#!/usr/bin/env bash
# run.sh LIST.json [PARTS]: tune.mjs in pieces with one CPU each, side by side, then the table. BUILD=NAME builds the module first.
{
set -euo pipefail
kl=~/.local/share/kotsubu-workers/kl; list=$1 n=${2:-4}; f=$(basename "$list" .json)
pass=$(for v in WIDTH EVERY FROM Q SETS BUTTER TIMES; do [[ -z ${!v:-} ]] || printf '%s=%q ' "$v" "${!v}"; done)
$kl run -n 1 -m 4 -t 0.2 "mkdir -p ../results ${BUILD:+&& bash native/proto/build.sh $BUILD}"
for i in $(seq 0 $((n - 1))); do NOSYNC=1 $kl run -n 1 -m 3 -t 0.4 "$pass SHARD=$i/$n OUT=../results/$f.$i.json node --wasm-enforce-bounds-checks native/proto/tune.mjs native/proto/$list" & done; wait
NOSYNC=1 $kl run -n 1 -m 2 -t 0.1 "node native/proto/show.mjs ../results/$f.[0-9]*.json"
exit
}
