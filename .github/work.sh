set -uo pipefail
export OUT=$PWD/out; mkdir -p "$OUT"
(
bash proto/land8.sh
) 2>&1 | tee "$OUT/log.txt"
code=${PIPESTATUS[0]}; echo "$code" > "$OUT/exit"; exit "$code"
