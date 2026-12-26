set -uo pipefail
export OUT=$PWD/out; mkdir -p "$OUT"
(
export BUILD_DIR=$PWD/build/native
prove="node native/proofs/memory/prove.mjs --limit 1200 --lines 14"
case $PART in
1) bash native/test/prove.sh planes_put 2>&1 | tail -25; bash native/test/prove.sh shrink_marks 2>&1 | tail -25 ;;
2) $prove mark_update update_rest slack_of planes_slack vp8_step begin_movie planes_new planes_free sequence_open sequence_add add_animation ;;
3) $prove reduce_near_columns reduce_far_columns copy_indices copy_words planes_update ; $prove --missing | tail -8 ;;
esac
) 2>&1 | tee "$OUT/log.txt"
code=${PIPESTATUS[0]}; echo "$code" > "$OUT/exit"; exit "$code"
