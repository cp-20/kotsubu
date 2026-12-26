p() { echo "== $*"; node native/proofs/memory/prove.mjs --limit 300 --lines 12 "$@" 2>&1 | grep -v '^$' | tail -c ${C:-1500}; }
C=5000 p --trace few_entries.loop_invariant_step.2 few_entries | grep -vE 'dfcc|write_set|contracts' 
p few_next_codes; p few_state; p few_table; p few_shorter; p some_later
