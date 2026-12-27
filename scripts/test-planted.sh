#!/usr/bin/env bash
# Would the proofs notice mistakes? test-planted.sh [1/3|2/3|3/3|programs|compiled] [OPTIONS] plants a part of those that planted.mjs knows, or all of them.
set -euo pipefail
cd "$(dirname "$0")/.."
part=${1:-} planted=native/proofs/memory/planted.mjs
if [[ $part != programs && $part != compiled ]]; then
    node $planted --shard "${part:-1/1}" "${@:2}"
fi
if [[ -z $part || $part == programs ]]; then
    (cd native/proofs && lake build)
    node native/proofs/memory/lean-compare.mjs
    node $planted --lean
fi
if [[ -z $part || $part == compiled ]]; then
    node $planted --compiled
fi
