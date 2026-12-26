set -uo pipefail
export OUT=$PWD/out; mkdir -p "$OUT"
(
find native -maxdepth 2 -name "*.c" ! -name zlib-reader.c -not -path "*/proofs/*" -delete; mkdir -p build/native/font build/native/avif/prefix/include
p="node native/proofs/memory/prove.mjs --memory 15"; $p --jobs 1 --limit 1000 --lines 6 --shard $PART/$PARTS read_head zlib_says_start read_tokens read_first_tokens zlib_read read_stream go_on read_carefully read_size read_rare zlib_says_lists zlib_says_uncompressed distance_level read_sizes read_lengths word_at follow_size size_level first_bits load_more zlib_says_place sort_symbols distance_enter read_codes > "$OUT/all.txt" 2>&1; code=$?; grep -v "SUCCESS\|^$" "$OUT/all.txt"
awk "/^FAILED/{n=substr(\$2,1,length(\$2)-1);f=0} /^proven/{n=\"\"} n&&!f&&match(\$0,/\[[A-Za-z_0-9]+\.[a-z_]+\.[0-9]+\]/){print n, substr(\$0,RSTART+1,RLENGTH-2);f=1}" "$OUT/all.txt" | while read n q; do $p --lines 60000 --limit 900 --trace $q $n 2>&1 | grep -v "^$\|^State\|^---\|^####" | cut -c1-240 | sed "s/([01 ]*)\$//" > "$OUT/trace-$n.txt"; done; exit $code
) 2>&1 | tee "$OUT/log.txt"
code=${PIPESTATUS[0]}; echo "$code" > "$OUT/exit"; exit "$code"
