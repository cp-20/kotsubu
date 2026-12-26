export BUILD_DIR=$PWD/build/native ALL_THERE=1
case $PART in
1) node native/proofs/memory/prove.mjs take_step --lines 30; MEMORY=13 node native/proofs/memory/check-writers.mjs take_step ;;
2) sed -i 's/^ \* Proof: z3 \*\/\nINLINE void\ntake_step//' native/deflate.c; perl -0pi -e 's/Proof: z3 \*\/\nINLINE void\ntake_step/Proof: separate *\/\nINLINE void\ntake_step/' native/deflate.c; node native/proofs/memory/prove.mjs take_step --lines 30 --limit 900 ;;
esac
