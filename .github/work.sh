set -uo pipefail
export OUT=$PWD/out; mkdir -p "$OUT"
(
for n in old new quick; do D=rig/w/$n; emcc -O3 -msimd128 -mrelaxed-simd -ffp-contract=off -I$D rig/worstcase.c $D/{vp8l,vp8l-any,vp8l-writer,output}.c -sSTACK_SIZE=524288 -sMODULARIZE=1 -sEXPORT_ES6=1 -sALLOW_MEMORY_GROWTH=1 -sEXPORTED_FUNCTIONS=_malloc,_free -sEXPORTED_RUNTIME_METHODS=HEAPU32 -sENVIRONMENT=node -o rig/w/$n.mjs & done; wait; k=0; for n in old new quick quick; do k=$((k+1)); node rig/climb.mjs rig/w/$n.mjs $((PART * 10 + k)) 400 $OUT/worst-$n-$k.json & done; wait
) 2>&1 | tee "$OUT/log.txt"
code=${PIPESTATUS[0]}; echo "$code" > "$OUT/exit"; exit "$code"
