# folders.sh RUN QUALITY: links that make-table.mjs reads
t=$(mktemp -d); for i in $1/out-*; do [ -d $i/q$2 ] && ln -s $i/q$2 $t/$(basename $i); done; echo $t
