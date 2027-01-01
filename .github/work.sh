set -uo pipefail
export OUT=$PWD/out; mkdir -p "$OUT"
gzip -dc .github/proofs.gz > "$HOME/proofs.jsonl"; export PROOF_STORE=$HOME/proofs.jsonl PROOF_STORE_NEW=$OUT/proofs-new.jsonl NODE_OPTIONS="--import $PWD/.github/share.mjs"
(
 export SECONDS_MOST=4500; bash try-next/cmp.sh
) 2>&1 | tee "$OUT/log.txt"
code=${PIPESTATUS[0]}; echo "$code" > "$OUT/exit"; exit "$code"
