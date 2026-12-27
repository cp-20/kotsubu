#!/usr/bin/env bash
# Check the proofs, and that the generated files are up to date.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="${BUILD_DIR:-$PWD/../../build/native}/lean"
mkdir -p "$LEAN_PATH"
for name in Names Rules Allocator Trial Claims Sizes Exact Allocation Memory Others All; do
    lean -j"${JOBS:-1}" -o "$LEAN_PATH/$name.olean" "$name.lean"
done
cd ../..
for file in native/geometry.h native/plan.h src/engine/geometry.mjs test/memory-plans.mjs; do
    lean -j1 --run native/proofs/Write.lean "${file##*/}" | cmp "$file" -
done
