# Does the test notice this mistake in its first files already? plant2.sh NAME SEED FROM TO
d=$(mktemp -d); cp -a native scripts "$d/"; cd "$d"
node -e 'const fs=require("fs"),[f,a,b]=process.argv.slice(1);const s=fs.readFileSync(f,"utf8");if(s.split(a).length!==2)throw new Error("not once: "+a);fs.writeFileSync(f,s.replace(a,()=>b))' native/jpeg-lanes.h "$3" "$4" || exit 9
out=$(timeout 300 bash native/test/run.sh jpeg 16 $2 2>&1); e=$?; echo "$1, seed $2: exit $e, $(grep -vE 'INFO|^samples of|^jpeg:|as samples' <<< "$out" | head -1 | cut -c1-200)"
