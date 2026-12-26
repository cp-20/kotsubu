export BUILD_DIR=$PWD/build/native ALL_THERE=1
try() { # FUNCTION FILE OPTIONS: prove it with these
    node -e 'const fs=require("fs"),[n,f,o]=process.argv.slice(1);let t=fs.readFileSync(f,"utf8");const at=t.indexOf("\nint\n"+n+"(");if(at<0)throw n;let head=t.slice(0,at).replace(/\/\* Proof: [^*]*\*\/$/,"");if(!head.endsWith("\n"))head+="\n";t=head+(o?`/* Proof: ${o} */`:"/* */")+t.slice(at);fs.writeFileSync(f,t);' $1 native/$2 "$3"
    echo "== $1 with: $3"; node native/proofs/memory/prove.mjs --file $2 $1 --limit 2400 --lines 12 --jobs 1 --again; }
P=deflate-parts.c D=deflate.c
case $PART in
1) for t in "png-writer 800" "png-models 300"; do taskset -c 0 bash native/test/run.sh $t 2>&1 | tail -4; done; (cd native/test; grep -n "case\|names" run.sh | head -5)
   node native/proofs/memory/prove.mjs block_runs write_sequences --lines 20 ;;
2) try write_parts $P "z3" ;;
3) try write_parts $P "no-tables"; try write_parts $P "separate no-tables" ;;
4) try write_parts $P "separate"; try write_parts $P "flat-tables" ;;
5) try deflate_small $D "any-loads" ;;
6) try deflate_small $D "any-loads separate"; try deflate_small $D "any-loads z3 separate" ;;
7) try deflate_small $D "any-loads no-tables"; try deflate_small $D "z3" ;;
8) MEMORY=13 node native/proofs/memory/check-writers.mjs write_sequences ;;
9) MEMORY=13 node native/proofs/memory/check-writers.mjs next_piece write_part sum_of_uses ;;
esac
