#!/usr/bin/env bash
# Keep the pictures made by the C and format tests. The module test needs
# all four sets to exercise rare loops, such as the readers of old TIFF files.
set -euo pipefail
cd "$(dirname "$0")/.."
KEEP=$(mktemp -d)
export KEEP
trap 'rm -rf -- "$KEEP"' EXIT
case $1 in
    codecs) bash scripts/one-cpu.sh bash scripts/test-native.sh codecs ;;
    1|2|3)
        # Only the programs. Nothing here waits for a theorem that they don't need.
        (cd native/proofs && lake build show judge)
        # Those that native/test/definitions.mjs compares with the formulas for z3
        (cd native/proofs && lake exe terms) | cmp - native/test/definitions.txt
        npm run test:formats -- --shard "$1/3" ;;
    module)
        for part in codecs 1 2 3; do
            tar --zstd -xf "build/files-$part.tar.zst" -C "$KEEP"
        done
        bash scripts/one-cpu.sh bash scripts/test-native.sh module
        exit ;;
    *) echo "Unknown part: $1" >&2; exit 2 ;;
esac
[[ -n $(find "$KEEP" -type f -print -quit) ]] || { echo "No pictures from $1" >&2; exit 1; }
tar --zstd -cf "build/files-$1.tar.zst" -C "$KEEP" .
