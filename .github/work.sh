set -uo pipefail
export OUT=$PWD/out; mkdir -p "$OUT"
(
set -e
case "$PART" in
  1) sed -i '/^#define VP8_SAYS$/a #define VP8_MODES_SAYS' native/vp8/levels.c
    set -- native/proofs/memory/prove.mjs --jobs 2 --memory 6 --limit 900 small_modes_surely next_small_mode read_small_modes mode_zero ;;
  2) sed -i '/^#define VP8_SAYS$/a #define VP8_MODES_SAYS' native/vp8/levels.c
    set -- native/proofs/memory/prove.mjs --jobs 2 --memory 6 --limit 900 next_modes mode_column read_modes start_border start_neighbours ;;
  3) sed -i '/^#define VP8_SAYS$/a #define VP8_MODES_SAYS' native/vp8/levels.c
    set -- native/test/vp8-mode-faults.mjs --jobs 2 --memory 6 --limit 900 --shard 1/2 next_small_mode read_small_modes small_modes_surely mode_zero next_modes mode_column read_modes ;;
  4) sed -i '/^#define VP8_SAYS$/a #define VP8_MODES_SAYS' native/vp8/levels.c
    set -- native/test/vp8-mode-faults.mjs --jobs 2 --memory 6 --limit 900 --shard 2/2 next_small_mode read_small_modes small_modes_surely mode_zero next_modes mode_column read_modes ;;
esac
node "$@" > "$OUT/proof.log" 2>&1 || { tail -c 1950 "$OUT/proof.log"; exit 1; }
tail -c 1000 "$OUT/proof.log"
) 2>&1 | tee "$OUT/log.txt"
code=${PIPESTATUS[0]}; echo "$code" > "$OUT/exit"; exit "$code"
