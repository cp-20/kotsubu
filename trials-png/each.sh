# each.sh: the cases of titles.mjs one by one, with times, every N-th of them
export ANY_CPUS=1 BUILD_DIR=$PWD/build/native KERNELS=$PWD/build/kernels ROOT=$PWD
mkdir -p $KERNELS; node trials-png/titles.mjs > build/titles.txt; wc -l build/titles.txt; first=$(node trials-png/titles.mjs all | head -1)
bash native/test/prove.sh "$first" 2>&1 | tail -4
source native/complete/env.sh; set +e; cd $ROOT; export tmp=$KERNELS binaryen=$(dirname "$(readlink -f "$(command -v emcc)")")/../bin
one() { local d=$(mktemp -d) s=$SECONDS; cp -r $KERNELS/proofs $d/; cp build/native/proven/proven.json $d/ 2>/dev/null; PROVEN=$d/proven.json timeout ${LIMIT:-1500} node native/test/prove.mjs $d/proofs "$1" > $d/log 2>&1; echo "$1: exit $? after $((SECONDS - s)) s: $(tail -c 300 $d/log | tr '\n' ' ')"; }
export -f one
awk "NR % ${N:-3} == ${K:-0}" build/titles.txt | tr '\n' '\0' | xargs -0 -P 4 -I{} bash -c 'one "$1"' _ {}
