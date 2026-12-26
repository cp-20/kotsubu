// node time-show.mjs FILE...: by CPU and group: the sum of the times, and the change of each picture (median) against the first module
import { readFileSync } from "node:fs";
const files = process.argv.slice(2).map(f => JSON.parse(readFileSync(f))), median = l => l.sort((a, b) => a - b)[l.length >> 1];
for (const cpu of new Set(files.map(f => f.cpu))) { console.log(cpu); const some = files.filter(f => f.cpu === cpu), rows = some.flatMap(f => f.rows), names = some[0].names;
    for (const g of new Set(rows.map(r => r.group))) { const l = rows.filter(r => r.group === g); console.log("  " + g.padEnd(9), String(l.length).padStart(3), names.map((n, i) => `${n} ${(l.reduce((s, r) => s + r.best[i], 0) / l.length).toFixed(3)} ms ${(100 * (median(l.map(r => r.best[i] / r.best[0])) - 1)).toFixed(1)}%`.padStart(24)).join(" ")); } }
