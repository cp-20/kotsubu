set -uo pipefail
export OUT=$PWD/out; mkdir -p "$OUT"
(
KINDS=recordings,photos,large,screens QS="80 90" bash native/proto/whole4.sh w=wl fat=fat new=sl
) 2>&1 | tee "$OUT/log.txt"
code=${PIPESTATUS[0]}; echo "$code" > "$OUT/exit"; exit "$code"
