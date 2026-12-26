set -uo pipefail
export OUT=$PWD/out; mkdir -p "$OUT"
(
names=("transform_block second_transform" transform_blocks transform read_slowly read_quickly read_levels next_macroblock vp8_more)
node native/proofs/memory/prove.mjs --jobs 2 --lines 24 --limit 1700 ${names[PART - 1]}
) 2>&1 | tee "$OUT/log.txt"
code=${PIPESTATUS[0]}; echo "$code" > "$OUT/exit"; exit "$code"
