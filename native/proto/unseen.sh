#!/usr/bin/env bash
# unseen.sh: pictures that nobody chose anything with
set -euo pipefail
node native/proto/others.mjs build-others.json 120
node -e 'const fs=require("fs"),r=f=>JSON.parse(fs.readFileSync(f));fs.writeFileSync("unseen-all.json",JSON.stringify([...r("native/proto/unseen-list.json"),...r("build-others.json").map(p=>({...p,kind:"jpeg"}))]))'
export PICTURES=$PWD/unseen-all.json SETS=photos,screens,drawings; bash native/proto/cloud-lib.sh unseen
