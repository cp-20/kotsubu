# Parts 1 to 6: variants. The others prove everything that changed.
if [ "$PART" -le 6 ]; then PARTS=6 bash proto/variants.sh; exit; fi
lscpu | grep "Model name"; export BUILD_DIR=$PWD/build/native
node native/proofs/memory/prove.mjs --file deflate-parts.c --file deflate-paths.c --file deflate.c --file deflate-blocks.c --file png-writer.c --shard $((PART - 6))/$((PARTS - 6)) --limit 900 --lines 60
