P="node native/proofs/memory/prove.mjs --memory 5 --jobs 1 --limit 200"
f=native/complete/codec.c; cp $f x.c; cp native/resize.h x.h
try() { echo "== $1"; $P add_animation 2>&1 | grep "^FAILED\|^proven\|It \|error" | cut -c1-220; cp x.c $f; cp x.h native/resize.h; }
draw() { sed -i "s|^/\* Draw all frames, and append them to the movie. \*/|/* Draw all frames, and append them to the movie. Proof: $1 */|" $f; }
draw separate; try separate
draw no-tables; try no-tables
node -e '
const fs=require("fs");let t=fs.readFileSync("native/complete/codec.c","utf8");
const x="	needs(!(when) || ((s)->img.filter == NULL ? (s)->w == (s)->img.width && (s)->h == (s)->img.height : \\\n		FILTER_OF(&(s)->img) && FILTER_SIDES_OF(&(s)->img) && (s)->img.filter->w == (s)->w && (s)->img.filter->h == (s)->h)) \\\n";
if(t.split(x).length!==2)throw 1;
t=t.replace(x,()=>"	needs(!(when) || (s)->img.filter == NULL || FILTER_OF(&(s)->img)) \\\n	needs(!(when) || ((s)->img.filter == NULL ? (s)->w == (s)->img.width && (s)->h == (s)->img.height : \\\n		FILTER_SIDES_OF(&(s)->img) && (s)->img.filter->w == (s)->w && (s)->img.filter->h == (s)->h)) \\\n");fs.writeFileSync("native/complete/codec.c",t)'
cp $f y.c; try split; cp y.c $f; draw separate; try "split, separate"
# without the numbers of the strips in what changes
sed -i 's|; when \&\& (f) != NULL \&\& (f)->strips != NULL: STRIPS_NUMBERS((f)->strips)||' native/resize.h; cmp -s x.h native/resize.h && echo NOT CHANGED; try "no strips in writes"
# without the strips in the filter
sed -i 's|(FILTER_BLOCKS(f) \&\& ((f)->way == WAY_LANCZOS ? FILTER_STRIPS(f) : (f)->strips == NULL))|(FILTER_BLOCKS(f))|' native/resize.h; cmp -s x.h native/resize.h && echo NOT CHANGED; try "no strips in FILTER"
rm x.c x.h y.c
