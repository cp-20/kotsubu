// node show.mjs RESULT.json...: every variant against the first one, by group
import { readFileSync } from "node:fs";
const rows = process.argv.slice(2).flatMap(f => JSON.parse(readFileSync(f))), names = Object.keys(rows[0].points);
const cut = (points, get) => points.map(p => [get(p), Math.log(p.bytes)]).filter(p => Number.isFinite(p[0])).sort((a, b) => a[0] - b[0]);
const area = (line, from, to) => { const at = x => { let k = 1; while (k < line.length - 1 && line[k][0] < x) k++; const [a, b] = [line[k - 1], line[k]]; return b[0] === a[0] ? b[1] : a[1] + (b[1] - a[1]) * (x - a[0]) / (b[0] - a[0]); }; let sum = 0; for (let k = 0; k < 100; k++) sum += at(from + (to - from) * (k + .5) / 100); return sum / 100; };
const difference = (a, b, get) => { const x = cut(a, get), y = cut(b, get); if (x.length < 2 || y.length < 2) return NaN; const from = Math.max(x[0][0], y[0][0]), to = Math.min(x.at(-1)[0], y.at(-1)[0]); return to > from ? 100 * (Math.exp(area(y, from, to) - area(x, from, to)) - 1) : NaN; };
const mean = l => l.reduce((a, b) => a + b, 0) / l.length, of = (l, f) => { const s = l.filter(Number.isFinite).sort((a, b) => a - b); return s.length ? s[Math.min(s.length - 1, Math.floor(f * s.length))] : NaN; };
const text = (v, n = 6) => (Number.isFinite(v) ? (v >= 0 ? "+" : "") + v.toFixed(1) : "").padStart(n), groups = [...new Set(rows.map(r => r.group))];
console.log("mean (median) % of bytes at the same ssimulacra2; then the mean by butteraugli and psnr; at Q80 bytes % and score; ms at Q80");
for (const n of names) {
    let line = n.padEnd(22), all = [];
    for (const g of groups) {
        const some = rows.filter(r => r.group === g), d = some.map(r => difference(r.points[names[0]], r.points[n], p => p.score)).filter(Number.isFinite); all.push(mean(d));
        const metric = get => mean(some.map(r => difference(r.points[names[0]], r.points[n], get)).filter(Number.isFinite));
        const q80 = some.flatMap(r => r.points[n].map((p, i) => [p, r.points[names[0]][i], r.ms[n]?.[i], r.ms[names[0]]?.[i]]).filter(p => p[0].q === 80));
        line += ` | ${g.slice(0, 6)} ${text(mean(d), 5)}(${text(of(d, .5), 5)}) b${text(metric(p => -p.butter), 5)} p${text(metric(p => p.psnr), 5)} Q80${text(100 * (q80.reduce((s, p) => s + p[0].bytes, 0) / q80.reduce((s, p) => s + p[1].bytes, 0) - 1), 5)}%${text(mean(q80.map(p => p[0].score - p[1].score)), 5)}` + (q80[0]?.[2] ? ` ${mean(q80.map(p => p[2])).toFixed(2)}ms` : "");
    }
    console.log(line + " || " + text(mean(all)));
}
if (process.env.BYQ) { console.log("by quality: bytes %, score"); for (const n of names.slice(1)) { let line = n.padEnd(22); for (const g of groups) { line += " | " + g.slice(0, 6); const some = rows.filter(r => r.group === g); for (const i of some[0].points[n].keys()) { const a = some.map(r => r.points[names[0]][i]), b = some.map(r => r.points[n][i]), sum = l => l.reduce((x, p) => x + p.bytes, 0); line += ` ${a[0].q}:${text(100 * (sum(b) / sum(a) - 1), 5)}${text(mean(b.map((p, j) => p.score - a[j].score)), 5)}${b[0].butter ? "/" + (100 * (mean(b.map((p, j) => p.butter)) / mean(a.map(p => p.butter)) - 1)).toFixed(1) : ""}`; } } console.log(line); } }
