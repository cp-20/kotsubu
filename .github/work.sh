set -uo pipefail
export OUT=$PWD/out; mkdir -p "$OUT"
(
if [ $PART = 9 ]; then node native/proofs/memory/lean.mjs --write; git diff --stat -- "native/proofs/Spec/*Followed.lean"; cp native/proofs/Spec/*Followed.lean $OUT/; node native/proofs/memory/prove.mjs --missing | tail -5; set -o pipefail; cd native/proofs && lake build 2>&1 | grep -A25 "error:\|Build completed\|failed" | head -c 20000; else node native/proofs/memory/prove.mjs --file png-reader.c --file bmp.c --shard $PART/8; fi
) 2>&1 | tee "$OUT/log.txt"
code=${PIPESTATUS[0]}; echo "$code" > "$OUT/exit"; exit "$code"
