# The last memory proofs, and the SIMD cases that are new
P="node native/proofs/memory/prove.mjs --memory 14 --jobs 1 --limit 1800"
case $PART in
1) $P alpha_open add_animation resize_new;;
2) tar -xf try-resize/old.tar; rm -f native/strips.[ch] native/finish.h; $P alpha_open;; # the same without my changes
3) bash native/test/prove.sh resize_packed;;
4) bash native/test/prove.sh resize_wide;;
5) bash native/test/prove.sh resize_dots resize_differ resize_finish resize_pack resize_sum resize_copy;;
esac 2>&1 | cut -c1-600
exit ${PIPESTATUS[0]}
