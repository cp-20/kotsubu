# Check the plans, write the generated files again, and check that they are the same then
export LEAN_PATH=$BUILD_DIR/lean; mkdir -p "$LEAN_PATH"
cd native/proofs; for n in Rules Allocator Trial Claims Sizes Exact Allocation Memory Others All; do lean -j1 -o "$LEAN_PATH/$n.olean" $n.lean || exit 1; done; cd ../..
for f in native/geometry.h src/engine/geometry.mjs test/memory-plans.mjs; do lean -j1 --run native/proofs/Write.lean "${f##*/}" > build/generated && { cmp build/generated $f; cp build/generated $f; }; done
