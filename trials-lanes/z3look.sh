# z3look.sh NAME: prove NAME, and show what z3 says to CBMC
real=$(command -v z3); mkdir -p build/zbin; rm -f build/z3all.txt; log=$PWD/build/z3all.txt
cat > build/zbin/z3 <<X
#!/bin/bash
out=\$(mktemp); $real "\$@" > \$out 2> \$out.err; r=\$?
{ echo "== \$* exit \$r \$(wc -c < \$out)"; head -c 300 \$out; echo; grep -n -m3 error \$out | cut -c1-600; head -c 300 \$out.err; } >> $log
cat \$out; rm -f \$out \$out.err; exit \$r
X
chmod +x build/zbin/z3; PATH=$PWD/build/zbin:$PATH timeout 300 node native/proofs/memory/prove.mjs --jobs 1 --memory 4 --limit 200 --lines 3 $1 | cut -c1-200; head -c 5000 $log
