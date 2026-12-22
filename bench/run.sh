#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if (( $# > 1 )) || [[ -n ${1:-} && ${1:-} != "--smoke" ]]; then
    echo "Usage: npm run bench [-- --smoke]" >&2
    exit 2
fi
node scripts/assemble.mjs --check
python3 bench/fixtures.py
node bench/measure.mjs "$@"
python3 bench/verify.py "$@"
node bench/report.mjs "$@"
