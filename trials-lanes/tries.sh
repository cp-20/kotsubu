p() { for n in "$@"; do node native/proofs/memory/prove.mjs --limit 1300 --lines 12 $n 2>&1 | grep -v '^$' | tail -c 3000; done; }
case $PART in 1) p says_step_known shorter_steps;; 2) p next_steps;; 3) p whole_steps narrow_steps;; 4) p some_later later_steps wide_steps;;
5) p one_first first_steps;; 6) p first_entries;; 7) p one_rest rest_steps;; 8) p one_code code_steps;; esac
