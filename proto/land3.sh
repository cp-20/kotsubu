export BUILD_DIR=$PWD/build/native ALL_THERE=1
try() { sed -i -z "s#/\* Proof: any-loads \*/\nint\n$1(#/* Proof: $3 */\nint\n$1(#" native/$2; grep -B1 -A1 "^int$" native/$2 | grep -A2 "Proof: $3"
    echo "== $1 with: $3"; node native/proofs/memory/prove.mjs $1 --limit 2400 --lines 30 --jobs 1 --again; }
case $PART in
1) node native/proofs/memory/prove.mjs add_step --lines 30; try deflate_small deflate.c "any-loads" ;;
2) try deflate_small deflate.c "any-loads separate" ;;
3) try deflate_small deflate.c "any-loads z3" ;;
4) MEMORY=13 node native/proofs/memory/check-writers.mjs add_step; try deflate_small deflate.c "any-loads flat-tables" ;;
esac
