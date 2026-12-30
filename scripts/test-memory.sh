#!/usr/bin/env bash
# The memory proofs: test-memory.sh [--shard 1/8] [OPTIONS]. All options are those of prove.mjs. The first part also has
# everything that checks the tools.
set -euo pipefail
cd "$(dirname "$0")/.."
here=native/proofs/memory
if [[ "$*" != *--shard* || "$*" == *"--shard 1/"* ]]; then
    node --test "$here"/{slice,lean,result}.test.mjs
    node "$here/prove.mjs" --missing
    node "$here/requests.mjs"
    node "$here/planted.mjs" --places
    node "$here/lean.mjs"
fi
exec node "$here/prove.mjs" "$@"
