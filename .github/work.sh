set -uo pipefail
export OUT=$PWD/out; mkdir -p "$OUT"
(
C=(write_chosen write_as cheapest_way); bash rig/chosen-job.sh ${C[PART - 1]}
) 2>&1 | tee "$OUT/log.txt"
code=${PIPESTATUS[0]}; echo "$code" > "$OUT/exit"; exit "$code"
