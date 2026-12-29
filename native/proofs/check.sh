#!/usr/bin/env bash
# Check the proofs, and that the generated files are up to date. `check.sh files` only does the latter.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="${BUILD_DIR:-$PWD/../../build/native}/lean"
mkdir -p "$LEAN_PATH"
# The first ones are what Write.lean needs.
names=(Names Rules Allocator Trial)
[[ ${1:-} == files ]] || names+=(Claims Sizes Exact Allocation Memory Others All)
for name in "${names[@]}"; do
    lean -j"${JOBS:-1}" -o "$LEAN_PATH/$name.olean" "$name.lean"
done
cd ../..
for file in native/geometry.h native/plan.h src/engine/geometry.mjs test/memory-plans.mjs; do
    lean -j1 --run native/proofs/Write.lean "${file##*/}" | cmp "$file" -
done
