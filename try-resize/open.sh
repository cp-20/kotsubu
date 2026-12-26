# The proofs that are still open, one for each machine, and all of those for SIMD
P="node native/proofs/memory/prove.mjs --memory 13 --jobs 1 --limit 1500"
case $PART in
1) $P add_dots add_packed_strips add_wide_strips;;
2) $P add_groups make_room next_group;;
3) $P allocate_strips;;
4) $P strips_new;;
5) $P take_rows; $P add_packed_strip add_wide_strip complete_blocks;;
6) bash native/test/prove.sh;;
esac 2>&1 | cut -c1-400
exit ${PIPESTATUS[0]}
