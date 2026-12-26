set -uo pipefail
export OUT=$PWD/out; mkdir -p "$OUT"
(
set -e
export BUILD_DIR="$PWD/build/native"
if [ "$PART" = 1 ]; then node native/proofs/memory/prove.mjs --missing; fi
node native/proofs/memory/prove.mjs --file vp8l-any.c --file vp8l.c --shard "$PART/$PARTS"
) 2>&1 | tee "$OUT/log.txt"
code=${PIPESTATUS[0]}; echo "$code" > "$OUT/exit"; exit "$code"
