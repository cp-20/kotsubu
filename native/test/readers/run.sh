#!/usr/bin/env bash
# Compare the definitions of file formats with other decoders: run.sh [NAME...]
set -euo pipefail
cd "$(dirname "$0")/../../.."
(cd native/proofs && lake build show)
[ $# -gt 0 ] || set -- $(cd native/test/readers && ls *.py | grep -v common.py | sed 's/\.py$//')
for name in "$@"; do
    echo "== $name"
    "${PYTHON:-build/bench-venv/bin/python}" "native/test/readers/$name.py"
done
