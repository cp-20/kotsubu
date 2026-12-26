# Parts 1 to 5: memory proofs. The others: times on EPYC
if [ $PART -le 5 ]; then node native/proofs/memory/prove.mjs --limit 700 --file strips.c --file resize.c --shard $PART/5 2>&1 | grep -v ^proven; exit ${PIPESTATUS[0]}; fi
bash try-resize/gha.sh "$1"
