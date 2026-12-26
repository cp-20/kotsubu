set -uo pipefail
export OUT=$PWD/out; mkdir -p "$OUT"
(
export BUILD_DIR=$PWD/build/native
case $PART in 1) N="bits_fetch bits_start";; 2) N="lanes_fetch";; 3) N="lanes_drop";; 4) node native/proofs/memory/lean.mjs --write; git status -s; cp native/proofs/Spec/JpegScanFollowed.lean $OUT/; export LEAN_PATH=$BUILD_DIR/lean; mkdir -p $LEAN_PATH/Spec; cd native/proofs; for n in Basic JpegMarkers JpegScanPlaces JpegScanFollowed; do lean -o $LEAN_PATH/Spec/$n.olean Spec/$n.lean > $OUT/$n.txt 2>&1; echo "$n $?"; done; exit 0;; esac
node native/proofs/memory/prove.mjs --limit 2400 $N 2>&1 | tail -c 6000
) 2>&1 | tee "$OUT/log.txt"
code=${PIPESTATUS[0]}; echo "$code" > "$OUT/exit"; exit "$code"
