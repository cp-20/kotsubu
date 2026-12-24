#!/usr/bin/env bash
# Compare the definitions of file formats with other decoders, and with our results: run.sh [NAME...]
set -euo pipefail
cd "$(dirname "$0")/../../.."
(cd native/proofs && lake build show)
[ $# -gt 0 ] || set -- results $(cd native/test/readers && ls *.py | grep -v common.py | sed 's/\.py$//')
for name in "$@"; do
    echo "== $name"
    if [ -f "native/test/readers/$name.mjs" ]; then
        node "native/test/readers/$name.mjs"
    else
        "${PYTHON:-build/bench-venv/bin/python}" "native/test/readers/$name.py"
    fi
done
