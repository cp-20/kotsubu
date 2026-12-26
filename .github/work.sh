set -uo pipefail
export OUT=$PWD/out; mkdir -p "$OUT"
(
set -e
export JOBS=2 MEMORY=7
case "$PART" in
1) node native/proofs/memory/check-writers.mjs make_pairs write_pairs deflate_match deflate_few ;;
2) node native/proofs/memory/check-writers.mjs deflate_four deflate_pairs
   node native/proofs/memory/prove.mjs --jobs 2 --memory 7 --limit 260 --file deflate-blocks.c ;;
esac
) 2>&1 | tee "$OUT/log.txt"
code=${PIPESTATUS[0]}; echo "$code" > "$OUT/exit"; exit "$code"
