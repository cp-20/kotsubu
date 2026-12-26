// Single pictures on all machines, and those that got slower: node pics.mjs FOLDER ID...
import fs from "node:fs"; const [dir, ...ids] = process.argv.slice(2), med = v => { v = [...v].sort((a, b) => a - b); return (v[v.length >> 1] + v[(v.length - 1) >> 1]) / 2; };
for (const o of fs.readdirSync(dir).filter(o => fs.existsSync(`${dir}/${o}/l.json`))) {
    const files = ["l", "p"].map(k => JSON.parse(fs.readFileSync(`${dir}/${o}/${k}.json`))), rows = files.flatMap(x => x.rows), packs = files[0].packs.slice(2);
    const ch = r => { const m = r.ms.map(med), b = Math.sqrt(m[0] * m[1]); return m.slice(2).map(x => 100 * x / b - 100); };
    console.log(o, fs.readFileSync(`${dir}/${o}/cpu.txt`, "utf8").replace(/Model name: */, "").trim(), packs.join(" "));
    console.log("  ", rows.filter(r => ids.includes(r.id)).map(r => `${r.id} ${ch(r).map(x => x.toFixed(1)).join(" ")}`).join(" | "));
    for (const [i, p] of packs.entries()) console.log("   slower with", p, rows.map(r => [r.id, ch(r)[i]]).filter(x => x[1] > 1).sort((a, b) => b[1] - a[1]).map(x => `${x[0]} ${x[1].toFixed(1)}`).join(", ") || "none");
}
