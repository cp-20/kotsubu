# The table of the encoder's time on this machine: table.sh EVERY
cd .speed-webp; lscpu | grep 'Model name' | tee $OUT/cpu.txt; bad=0; try() { "$@" || { echo "## FAILED: $*"; bad=1; }; }
export F=--wasm-enforce-bounds-checks
bash build.sh w second fine stat > $OUT/build.txt 2>&1 & node pictures.mjs $1 photos large screens drawings & wait
grep -A3 error $OUT/build.txt | head -40
try taskset -c 1 node $F profile.mjs $OUT/profile.json w second fine > $OUT/profile.txt; cut -c1-900 $OUT/profile.txt
try taskset -c 1 node $F total.mjs w second > $OUT/total.txt; try taskset -c 1 node total.mjs w second >> $OUT/total.txt; cat $OUT/total.txt
try bash count.sh w second fine
try node $F same.mjs second fine stat second-count
for n in w second fine; do try node $F ops.mjs $n > $OUT/ops-$n.txt & done; try node $F stat.mjs > $OUT/stat.txt; wait
cp out/*-ops.json out/*.wat $OUT/; cat $OUT/stat.txt; head -30 $OUT/ops-second.txt; ! grep -q '## FAILED' $OUT/*.txt
