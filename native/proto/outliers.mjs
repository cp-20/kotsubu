// node outliers.mjs NAME FILES...: pictures where this variant is worst against the first one
import { readFileSync } from "node:fs"; const [name, ...files] = process.argv.slice(2), rows = files.flatMap(f => JSON.parse(readFileSync(f))), base = Object.keys(rows[0].points)[0];
const cut = p => p.map(p => [p.score, Math.log(p.bytes)]).sort((a, b) => a[0] - b[0]);
const area = (line, from, to) => { const at = x => { let k = 1; while (k < line.length - 1 && line[k][0] < x) k++; const [a, b] = [line[k - 1], line[k]]; return b[0] === a[0] ? b[1] : a[1] + (b[1] - a[1]) * (x - a[0]) / (b[0] - a[0]); }; let s = 0; for (let k = 0; k < 100; k++) s += at(from + (to - from) * (k + .5) / 100); return s / 100; };
const d = rows.map(r => { const x = cut(r.points[base]), y = cut(r.points[name]), from = Math.max(x[0][0], y[0][0]), to = Math.min(x.at(-1)[0], y.at(-1)[0]); return [100 * (Math.exp(area(y, from, to) - area(x, from, to)) - 1), r]; }).filter(r => Number.isFinite(r[0])).sort((a, b) => b[0] - a[0]);
console.log("worse:", d.filter(r => r[0] > 0).length, "of", d.length);
for (const [v, r] of d.slice(0, 9)) console.log(v.toFixed(1), r.group, r.id, `${r.w}x${r.h}`, [base, name].map(n => r.points[n].map(p => `${p.bytes}:${p.score.toFixed(1)}`).join(" ")).join("  |  "));
