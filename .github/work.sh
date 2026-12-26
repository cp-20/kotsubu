set -uo pipefail
export OUT=$PWD/out; mkdir -p "$OUT"
(
VARIANTS="always= w8=-DWORTH=8 w4=-DWORTH=4 w2=-DWORTH=2 w4noparser=-DWORTH=4,-DNO_PARSER" bash proto/variants.sh
) 2>&1 | tee "$OUT/log.txt"
code=${PIPESTATUS[0]}; echo "$code" > "$OUT/exit"; exit "$code"
