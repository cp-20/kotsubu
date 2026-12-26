export BUILD_DIR=$PWD/build/native OUT_DIR=$PWD/build/wasm
rm -rf native/proto; find native -maxdepth 1 -type d -name 'vp8?*' -exec rm -r {} +
node native/test/vectors.mjs --write 2>&1 | tail -5; cp docs/simd.md ../simd.md; git -C . status 2>/dev/null | head -1
bash scripts/one-cpu.sh bash native/compact.sh > ../compact.txt 2>&1 || tail -5 ../compact.txt
bash scripts/one-cpu.sh bash native/test/simd.sh 2>&1 | tail -15
