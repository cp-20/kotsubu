#!/usr/bin/env bash
# draw.sh: on the lab server: which finer steps make these drawings larger? And one picture with all of them
set -euo pipefail
cd "$(dirname "$0")/../.."
ls build/proto/h.mjs build/proto/old.mjs
SETS=drawings EVERY=1 ONLY=007,101,094,047,040,042,058,082,055,103 Q=50,60,70,80,85,90,93 BUTTER=1 OUT=$PWD/build/draw.json node --wasm-enforce-bounds-checks native/proto/tune.mjs native/proto/draw.json 2>&1
node -e '
const rows=JSON.parse(require("fs").readFileSync("build/draw.json")),n=Object.keys(rows[0].points);
for(const r of rows){console.log(r.id,r.w+"x"+r.h);for(const v of n)console.log("  "+v.padEnd(12)+r.points[v].map(p=>(p.bytes+" "+p.score.toFixed(1)+" "+p.butter.toFixed(2)).padStart(18)).join(""))}'
node --input-type=module -e '
import sharp from "sharp"; const c=[];let y=0,x=0,wide=0;for(const i of ["007","101","094","047","040","042","058","082","055","103"]){const f="../cache/360/drawings-"+i+".png",m=await sharp(f).metadata();if(y+m.height>800){y=0;x+=370}c.push({input:f,left:x,top:y});y+=m.height+10;wide=Math.max(wide,x+370)}
await sharp({create:{width:wide,height:820,channels:3,background:"#f0f"}}).composite(c).png().toFile("build/draw.png")'
