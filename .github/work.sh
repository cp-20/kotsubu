set -uo pipefail
export OUT=$PWD/out; mkdir -p "$OUT"
(
bash trials-lanes/tries.sh
) 2>&1 | tee "$OUT/log.txt"
code=${PIPESTATUS[0]}; echo "$code" > "$OUT/exit"; exit "$code"
