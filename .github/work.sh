set -uo pipefail
export OUT=$PWD/out; mkdir -p "$OUT"
(
COUNT=1 bash .speed-lzw/parts.sh base same nolong longempty nopixels oldsource farsource nearsource nobehind half
) 2>&1 | tee "$OUT/log.txt"
code=${PIPESTATUS[0]}; echo "$code" > "$OUT/exit"; exit "$code"
