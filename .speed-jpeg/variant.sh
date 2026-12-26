#!/usr/bin/env bash
# variant.sh FROM NAME 'node expression that edits: edit(file, from, to)'
set -euo pipefail
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT; tar xzf ".speed-jpeg/v/$1.src" -C "$t"
(cd "$t/native" && node -e 'const fs=require("fs");const edit=(f,a,b)=>{const s=fs.readFileSync(f,"utf8");if(s.split(a).length!==2)throw new Error(f+": not once: "+a);fs.writeFileSync(f,s.replace(a,()=>b))};'"$3")
tar czf ".speed-jpeg/v/$2.src" -C "$t" native
