# table.sh for both qualities, the odd machines begin with 90
O=$OUT; for q in $( ((PART % 2)) && echo 90 80 || echo 80 90 ); do export OUT=$O/q$q QUALITY=$q; mkdir -p $OUT; (bash .speed-webp/table.sh 5) || exit 1; cp $OUT/cpu.txt $O/; done
