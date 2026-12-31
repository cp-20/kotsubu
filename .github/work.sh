set -uo pipefail
export OUT=$PWD/out; mkdir -p "$OUT"
gzip -dc .github/proofs.gz > "$HOME/proofs.jsonl"; export PROOF_STORE=$HOME/proofs.jsonl PROOF_STORE_NEW=$OUT/proofs-new.jsonl NODE_OPTIONS="--import $PWD/.github/share.mjs"
(
set -euo pipefail
export BUILD_DIR="$PWD/build/native" OUT_DIR="$PWD/build/wasm"
bad=0
node native/proofs/memory/planted.mjs --places 2>&1 | tee "$OUT/places.log" || bad=1
jobs=1
limit=3400
case "$PART" in
  1) names='look_up_symbols' ;;
  2) names='colors_and_cache_8 colors_and_cache_large whole_colors_8 whole_colors_large only_green_8 only_green_large' ;;
esac
node native/proofs/memory/prove.mjs --jobs "$jobs" --memory 13 --limit "$limit" --patience 91 --lines 9 $names 2>&1 | tee "$OUT/proofs.log" | grep -E "^(FAILED|proven|[0-9]+ of |These took|No |Nothing |Error|problem)" || bad=1
node --input-type=module - "$OUT/proofs.log" $names > "$OUT/selected" <<'JS'
import { readFileSync } from "node:fs";
const [, , path, ...names] = process.argv, results = readFileSync(path, "utf8").split("\n");
const keys = [["look_up_symbols","the first cached green sample is the low byte"],["look_up_symbols","the next cached green sample repeats the first"],["look_up_symbols","the last green sample ignores its own slot"],["look_up_symbols","a green lookup accepts an unwritten middle sample"],["look_up_symbols","a green lookup starts from the second pixel"],["look_up_symbols","a cached green look-up subtracts a wrapped fresh position at pointer width"],["look_up_symbols","a green lookup can advance past its three physical stores"],["look_up_symbols","a whole lookup advances over one extra component"],["look_up_symbols","the next whole lookup always starts with green"],["look_up_symbols","the whole lookup writes the following component first"],["look_up_symbols","the whole lookup takes bits from the start of the load"],["look_up_symbols","the whole lookup resumes at green after a short read"]];
for (const [name, key] of keys) {
    if (!names.includes(name) || results.some(row => row.startsWith("FAILED " + name + " "))) continue;
    if (results.some(row => row.startsWith("proven " + name + " "))) console.log(key);
}
JS
mapfile -t selected < "$OUT/selected"
if (( ${#selected[@]} )); then
  node native/proofs/memory/planted.mjs --jobs "$jobs" "${selected[@]}" 2>&1 | tee "$OUT/controls.log" | grep -E "^(accepted:|refused:|NOT |[0-9]+ of |Error:)" || bad=1
fi
exit "$bad"
) 2>&1 | tee "$OUT/log.txt"
code=${PIPESTATUS[0]}; echo "$code" > "$OUT/exit"; exit "$code"
