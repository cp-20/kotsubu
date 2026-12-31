set -uo pipefail
export OUT=$PWD/out; mkdir -p "$OUT"
gzip -dc .github/proofs.gz > "$HOME/proofs.jsonl"; export PROOF_STORE=$HOME/proofs.jsonl PROOF_STORE_NEW=$OUT/proofs-new.jsonl NODE_OPTIONS="--import $PWD/.github/share.mjs"
(
set -euo pipefail
export BUILD_DIR="$PWD/build/native" OUT_DIR="$PWD/build/wasm"
bad=0
node native/proofs/memory/planted.mjs --places 2>&1 | tee "$OUT/places.log" || bad=1
jobs=1
limit=3500
if test "$PART" = 2; then
  node native/proofs/memory/planted.mjs --jobs 1 'one more step than the initialized prefix changes' 'the item code has a different low bit from the one in the header' 'the items use the second code as their first one' 2>&1 | tee -a "$OUT/controls.log" | grep -E "^(accepted:|refused:|NOT |[0-9]+ of |Error:)" || bad=1
fi
case "$PART" in
  1) names='read_fast open_main_picture read_loop'; limit=2320 ;;
  2) names='cheapest_way'; limit=2580 ;;
  3) names='find_groups' ;;
  4) names='drop_tokens pack_everything pack_last green_and_cache_8 green_and_cache_large'; limit=2520 ;;
  5) names='put_codes' ;;
  6) names='turn_rows' ;;
esac
node native/proofs/memory/prove.mjs --jobs "$jobs" --memory 13 --limit "$limit" --patience 91 --lines 9 $names 2>&1 | tee "$OUT/proofs.log" | grep -E "^(FAILED|proven|[0-9]+ of |These took|No |Nothing |Error|problem)" || bad=1
node --input-type=module - "$OUT/proofs.log" $names > "$OUT/selected" <<'JS'
import { readFileSync } from "node:fs";
const [, , path, ...names] = process.argv, results = readFileSync(path, "utf8").split("\n");
const keys = [["find_groups","the initial group keeps levels outside its scan band"],["find_groups","a refinement group treats an old level as a new sign"],["find_groups","the end of a block is marked only on an empty mask"],["find_groups","the end of a full square is taken from all its old levels"],["find_groups","the second pair repeats the initial empty flags"],["find_groups","a correction-only level gains its own token"],["find_groups","the all-level mask loses the old correction positions"],["find_groups","a padded square changes the last-place flags"],["find_groups","empty squares are counted instead of occupied ones"],["find_groups","the final occupied square is left out"],["find_groups","only the first seven groups of a mask are listed"],["find_groups","a group at the start of a pair is placed at the end"],["find_groups","the second square repeats the group mask of the first"],["find_groups","the second square gets the offset of its predecessor"],["find_groups","the last real square of a pair is skipped"],["find_groups","the group offsets advance by one square for every two"],["find_groups","the first group replaces an earlier one"],["find_groups","the group count leaves out the second member of every pair"],["cheapest_way","the route ends beyond the chosen step"],["cheapest_way","what follows a run is looked up behind its block"],["cheapest_way","the best copy points back to the block boundary"],["turn_rows","the last input row is copied from its predecessor"],["turn_rows","the two halves of a transposed column are swapped"],["turn_rows","a transposed row at stride 193 loses its final byte"],["turn_rows","transposition writes one byte of padding"],["turn_rows","the first group is repeated in a wide plane"],["turn_rows","the high transposed samples repeat the lower four"],["turn_rows","the last shuffle drops every second input line"],["put_codes","the first step in a fax line reads one bit too few"],["put_codes","a black makeup count uses the white run code"],["put_codes","a terminating word restarts with 64 pixels"],["put_codes","the last shared run always counts as 1792 pixels"],["put_codes","clearing the escape removes a valid run"]];
for (const [name, key] of keys) {
    if (!names.includes(name) || results.some(row => row.startsWith("FAILED " + name + " "))) continue;
    if (results.some(row => row.startsWith("proven " + name + " "))) console.log(key);
}
JS
mapfile -t selected < "$OUT/selected"
if (( ${#selected[@]} )); then
  node native/proofs/memory/planted.mjs --jobs "$jobs" "${selected[@]}" 2>&1 | tee -a "$OUT/controls.log" | grep -E "^(accepted:|refused:|NOT |[0-9]+ of |Error:)" || bad=1
fi
exit "$bad"
) 2>&1 | tee "$OUT/log.txt"
code=${PIPESTATUS[0]}; echo "$code" > "$OUT/exit"; exit "$code"
