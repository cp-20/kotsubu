// How much of a difference is the same for each picture, and how much grows with its time: node fixed.mjs FOLDER PACKAGE PART...
import { readFileSync } from "node:fs"; const [dir, name, ...parts] = process.argv.slice(2), med = v => { v = [...v].sort((a, b) => a - b); return (v[v.length >> 1] + v[(v.length - 1) >> 1]) / 2; };
for (const p of parts) { const x = JSON.parse(readFileSync(`${dir}/out-${p}/p.json`)), k = x.packs.indexOf(name), d = x.rows.map(r => { const m = r.ms.map(med), b = Math.sqrt(m[0] * m[1]); return [b, m[k] - b]; });
    // Theil-Sen: the median of the slopes between all pairs
    const slopes = []; for (let i = 0; i < d.length; i++) for (let j = 0; j < i; j++) if (Math.abs(d[i][0] - d[j][0]) > .2) slopes.push((d[i][1] - d[j][1]) / (d[i][0] - d[j][0])); const s = med(slopes), c = med(d.map(([b, y]) => y - s * b));
    console.log(readFileSync(`${dir}/out-${p}/cpu.txt`, "utf8").replace(/Model name: */, "").trim(), `| for each picture ${(1000 * c).toFixed(0)} µs, and ${(100 * s).toFixed(1)} % of its time | median ${med(d.map(a => a[0])).toFixed(2)} ms`); }
