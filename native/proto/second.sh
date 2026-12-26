# second.sh DIR: put the second commit into a copy of the checkout without the experiments (never in the worktree)
[[ $PWD != $HOME/.t3/* ]] || exit 1
mkdir -p ../second && cp native/$1/{encoder.c,block.h} ../second/
rm -rf native/proto; find native -maxdepth 1 -type d -name 'vp8?*' -exec rm -r {} +
cp ../second/* native/vp8/
node -e '
const fs=require("fs"),e=(p,...l)=>{let s=fs.readFileSync(p,"utf8");for(const[a,b]of l){if(s.split(a).length!==2)throw Error(p+": "+a);s=s.replace(a,()=>b)}fs.writeFileSync(p,s)};
e("native/test/kernels.c",["	return best_submode(wasm_v128_load(edge), wasm_v128_load(source), score, predictions);\n","	vec scores[3];\n	score_submodes(wasm_v128_load(edge), wasm_v128_load(source), score, predictions, scores);\n	return least_score(scores);\n"]);'
