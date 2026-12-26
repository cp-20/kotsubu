#!/usr/bin/env bash
# real.sh LABEL LIST MODULE...: cloud-real.sh on PARTS machines, then the tables
{
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); label=$1 list=$2
pass=$(for v in WIDTH EVERY FROM Q SETS BUTTER NOTIMES; do [[ -z ${!v:-} ]] || printf '%s=%q ' "$v" "${!v}"; done)
log=$(mktemp); LINES_EACH=6 ~/.local/share/kotsubu-workers/gha -p "${PARTS:-10}" -t 40 -T emscripten "$label" "$pass bash native/proto/cloud-real.sh ${*:2}" > "$log" 2>&1 || tail -60 "$log"
out=$(ls -dt ~/.local/share/kotsubu-workers/reports/gha/*-"$label"-* | head -1); echo "$out"
BYQ=1 node "$here/show.mjs" "$out"/out-*/"$list".*.json; [[ ${NOTIMES:-} ]] || node "$here/time-show.mjs" "$out"/out-*/time.*.json
exit
}
