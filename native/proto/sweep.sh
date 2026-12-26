#!/usr/bin/env bash
# sweep.sh LABEL LIST...: these lists on 10 machines of GitHub Actions, then their tables. The settings of tune.mjs are variables.
{
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); label=$1; shift
pass=$(for v in WIDTH EVERY FROM Q SETS BUTTER TIMES MODULES; do [[ -z ${!v:-} ]] || printf '%s=%q ' "$v" "${!v}"; done)
log=$(mktemp); LINES_EACH=6 ~/.local/share/kotsubu-workers/gha -p "${PARTS:-10}" -t 40 -T emscripten "$label" "$pass bash native/proto/cloud.sh $*" > "$log" 2>&1 || { tail -60 "$log"; }
out=$(ls -dt ~/.local/share/kotsubu-workers/reports/gha/*-"$label"-* | head -1); echo "$out"
for list in "$@"; do echo "== $list"; node "$here/show.mjs" "$out"/out-*/"$list".*.json; done
exit
}
