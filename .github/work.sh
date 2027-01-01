set -uo pipefail
export OUT=$PWD/out; mkdir -p "$OUT"
gzip -dc .github/proofs.gz > "$HOME/proofs.jsonl"; export PROOF_STORE=$HOME/proofs.jsonl PROOF_STORE_NEW=$OUT/proofs-new.jsonl NODE_OPTIONS="--import $PWD/.github/share.mjs"
(
set -e -o pipefail; rm -rf dist; cp -r .numbers/pkg dist; node .numbers/get.mjs $PART/$PARTS | tail -3; node .numbers/final.mjs $PART/$PARTS $OUT/f-$PART.json
) 2>&1 | tee "$OUT/log.txt"
code=${PIPESTATUS[0]}; echo "$code" > "$OUT/exit"; exit "$code"
