// node whole-show.mjs FILE...: by CPU and group, then all EPYC machines together: sums of the times, the median change, bytes, and pictures above 5 ms
import { readFileSync } from "node:fs";
const files = process.argv.slice(2).map(f => JSON.parse(readFileSync(f))), median = l => l.sort((a, b) => a - b)[l.length >> 1], names = files[0].packs.map(p => p.split("/").pop());
const show = (title, rows) => { console.log(title); for (const g of [...new Set(rows.map(r => r.group))]) { const l = rows.filter(r => r.group === g), sum = i => l.reduce((s, r) => s + r.best[i], 0), size = i => l.reduce((s, r) => s + r.sizes[i], 0);
    console.log("  " + g.padEnd(14), String(l.length).padStart(3), names.map((n, i) => `${n} ${(sum(i) / l.length).toFixed(3)} ms (${(100 * (sum(i) / sum(0) - 1)).toFixed(1)} %, median ${(100 * (median(l.map(r => r.best[i] / r.best[0])) - 1)).toFixed(1)} %)`).join(" | "), `| bytes ${(100 * (size(2) / size(0) - 1)).toFixed(1)} % | above 5 ms: ${l.filter(r => r.best[0] > 5).length} -> ${l.filter(r => r.best[2] > 5).length}`, l.filter(r => r.best[0] <= 5 && r.best[2] > 5).map(r => `${r.id} ${r.best[0].toFixed(2)} -> ${r.best[2].toFixed(2)}`).join(", ")); } };
for (const cpu of new Set(files.map(f => f.cpu))) show(cpu, files.filter(f => f.cpu === cpu).flatMap(f => f.rows));
show("all EPYC machines", files.filter(f => f.cpu.includes("EPYC")).flatMap(f => f.rows));
