export BUILD_DIR=$PWD/build/native
s() { sed -i -z "s@there is no memory. \*/\nstatic int\nadd_piece@there is no memory.\n * Proof: $1 */\nstatic int\nadd_piece@; s@\n\nint\nwrite_parts@\n\n/* Proof: $1 */\nint\nwrite_parts@" native/deflate-parts.c; }
case $PART in 2) s z3 ;; 3) s separate ;; esac
[ $PART = 4 ] && MEMORY=13 node native/proofs/memory/check-writers.mjs add_piece next_piece write_part sum_of_uses || node native/proofs/memory/prove.mjs --file deflate-parts.c --jobs 1 --limit 1500 --lines 30
