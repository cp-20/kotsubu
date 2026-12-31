#!/usr/bin/env bash
# Everything from the downloads to the page. See bench/README.md.
set -euo pipefail
cd "$(dirname "$0")/.."
if (( $# > 1 )) || [[ -n ${1:-} && ! $1 =~ ^--(smoke|every=[0-9]+)$ ]]; then
    echo "Usage: npm run bench [-- --smoke | --every=N]" >&2
    exit 2
fi
run=run; [[ -z ${1:-} ]] || { run=${1#--}; run=${run/=/}; }
node scripts/assemble.mjs --check
node bench/fetch.mjs "$@"
# Only the times need a CPU for themselves.
bash scripts/one-cpu.sh node bench/versus.mjs times "$@"
node bench/versus.mjs scores "$@"
node bench/quality.mjs "$@"
node bench/versus-join.mjs "$@"
node bench/versus-pictures.mjs "$@"
node bench/report.mjs "bench/local/$run/results.json" "bench/local/$run"
