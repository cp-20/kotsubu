export BUILD_DIR=$PWD/build/native OUT_DIR=$PWD/build/wasm
NEW="fetch_group lanes_fetch lanes_start lanes_next lanes_split listed_change long_change strange_changes sum_changes known_firsts any_firsts same_firsts listed_firsts summed_firsts mcus_to_row lanes_tables lanes_begin lane_row lane_rows lanes_follow"
case $PART in
1) for s in "250 1226" "250 77"; do bash native/test/run.sh jpeg $s & done; wait ;;
2) bash native/test/prove.sh twins; bash native/test/prove.sh jpeg_fetched jpeg_changes jpeg_steps jpeg_filled jpeg_odd jpeg_value ;;
3) node native/proofs/memory/prove.mjs --limit 1500 $NEW ;;
*) node native/proofs/memory/prove.mjs --limit 1500 --file jpeg-lanes.h --file jpeg-steps.h --file jpeg-coefficients.h --shard $((PART - 3))/3 ;;
esac
