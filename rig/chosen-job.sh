/usr/bin/time -f "%M KB, %e s" node native/proofs/memory/prove.mjs --limit 900 $1 2>&1 | grep -E "proven|FAILED|isn.t|KB|memory|limit|keep" | cut -c1-250
