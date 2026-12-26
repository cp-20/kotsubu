# lab.sh PACK...: bytes on the lab server, and the pictures that lose most
set -e; W=../work; bash proto/build.sh new native
for p in "$@"; do echo "== $p"; MS=0 node proto/turns.mjs $W/$p.pack $W/new.$p.tsv base new; node proto/times.mjs start,new $W/new.$p.tsv | grep -v start | cut -c1-80; awk -F'\t' '{printf "%.1f %s %sx%s %s %s\n", 100*($8/$6-1), $1, $2, $3, $6, $8}' $W/new.$p.tsv | sort -rn > $W/worst; head -3 $W/worst; done
