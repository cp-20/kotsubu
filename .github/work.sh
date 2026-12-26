set -uo pipefail
export OUT=$PWD/out; mkdir -p "$OUT"
(
set -eu
s=0
node native/proofs/memory/prove.mjs --jobs 3 --limit 500 --shard "$PART/$PARTS" complete_rows keep_history decode_rows > "$OUT/split.log" 2>&1 || s=$?
tail -c 2000 "$OUT/split.log"
for file in "${BUILD_DIR:-build/native}"/memory/{bad,good}_png_*/proven; do
    guard=$(basename "$(dirname "$file")")
    verdict=$(sed -n '3p' "$file")
    echo "$guard $verdict"
    case "$guard-$verdict" in bad_png_*-refused | good_png_*-proven) ;; *) exit 1 ;; esac
done
exit "$s"
) 2>&1 | tee "$OUT/log.txt"
code=${PIPESTATUS[0]}; echo "$code" > "$OUT/exit"; exit "$code"
