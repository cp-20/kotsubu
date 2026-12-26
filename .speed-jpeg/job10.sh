export BUILD_DIR=$PWD/build/native OUT_DIR=$PWD/build/wasm LOG=/tmp
case $PART in
1) taskset -c 0 bash native/test/run.sh jpeg 300 1226 & a=$!; taskset -c 1 bash native/test/run.sh jpeg 300 5; e=$?; wait $a || e=1
   node .speed-jpeg/fetch.mjs; bash .speed-jpeg/build.sh joined s4; WIDTHS=128,200,240,360,720,1000 node --wasm-enforce-bounds-checks .speed-jpeg/compare.mjs build/joined build/s4 || e=1; exit $e ;;
2) node native/proofs/memory/prove.mjs --limit 1500 --lines 40 single_codes lane_singles lane_full lanes_full lanes_tables worth_lanes lanes_loss lane_step ;;
3) node native/proofs/memory/prove.mjs --missing; bash native/test/prove.sh twins ;;
4|5|6|7) WIDTH=360 bash .speed-jpeg/duels.sh 5 fewtag2 s4 ;;
8) WIDTH=200 bash .speed-jpeg/duels.sh 4 fewtag2 s4 ;;
*) WIDTH=720 bash .speed-jpeg/duels.sh 3 fewtag2 s4 ;;
esac
