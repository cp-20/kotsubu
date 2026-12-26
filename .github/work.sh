set -uo pipefail
export OUT=$PWD/out; mkdir -p "$OUT"
(
LATER=1500 EACH=6 NODE=420 WORKERD=420 bash .speed-first/job.sh old before new l1
) 2>&1 | tee "$OUT/log.txt"
code=${PIPESTATUS[0]}; echo "$code" > "$OUT/exit"; exit "$code"
