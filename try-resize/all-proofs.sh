# 1 to 5: ways to prove what takes long. 6 to 10: all memory proofs that are not known yet
P="node native/proofs/memory/prove.mjs"
option() { # FILE LINE OPTIONS
    sed -i "s|$2 \*/|$2 Proof: $3 */|" $1; grep -n "Proof: $3" $1; }
last="resizable() in geometry.h is false, or if memory runs out."
case $PART in
1) $P --memory 13 --jobs 1 --limit 1500 allocate resize_new;;
2) option native/resize.h "$last" "inline resize_free"; $P --memory 13 --jobs 1 --limit 1500 resize_new;;
3) option native/resize.h "$last" "separate"; $P --memory 13 --jobs 1 --limit 1500 resize_new;;
4) sed -i "s|Proof: inline strips_free \*/|Proof: inline strips_free; parts 2 */|" native/strips.h; $P --memory 6 --jobs 2 --limit 1500 strips_new;;
5) option native/resize.h "$last" "inline resize_free; separate"; $P --memory 13 --jobs 1 --limit 1500 resize_new;;
*) $P --also try-resize/known/memory --shard $((PART - 5))/5 --limit 1800 2>&1 | grep -v "^proven.*as before";;
esac 2>&1 | cut -c1-400
code=${PIPESTATUS[0]}
tar --zstd -cf $OUT/memory.tar.zst -C build/native $(cd build/native; find memory -name proven)
exit $code
