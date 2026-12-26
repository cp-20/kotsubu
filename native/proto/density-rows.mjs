// density.mjs: what predicts how many places coarser than h a picture may get? Tables of rooms at three sizes, with the sizes of the sources
import { readFileSync, readdirSync } from "node:fs";
const R = process.env.HOME + "/.local/share/kotsubu-workers/reports/gha/", list = new Map(JSON.parse(readFileSync("bench/pictures.json")).map(p => [p.id, p])), rows = [];
for (const d of readdirSync(R).filter(d => d.startsWith("5b159421-room"))) for (const o of readdirSync(R + d).filter(o => o.startsWith("out-"))) for (const f of readdirSync(`${R}${d}/${o}`).filter(f => f.startsWith("room.") && f.endsWith("json")))
    for (const r of JSON.parse(readFileSync(`${R}${d}/${o}/${f}`))) { const p = list.get(r.group + "/" + r.id); rows.push({ ...r, size: +/room(\d+)/.exec(d)[1], factor: (p.width ?? p.w) / r.w, pixels: r.w * r.h }); }
const m = l => l.reduce((a, b) => a + b, 0) / l.length, qs = rows[0].points["0.3.0"].map(p => p.q), some = [2, 3, 5, 6, 8].filter(i => qs[i]);
const table = (title, key, limits, only = () => true) => { console.log("\n" + title.padEnd(34), "n".padStart(4), some.map(i => ("Q" + qs[i]).padStart(24)).join("")); limits.forEach((low, k) => { const s = rows.filter(r => only(r) && key(r) >= low && key(r) < (limits[k + 1] ?? Infinity)); if (s.length < 5) return;
    for (const n of ["+0 places", "+2"]) console.log(`${low}.. ${n}`.padEnd(34), String(s.length).padStart(4), some.map(i => { const d = k => m(s.map(r => r.points[n][i][k] - r.points["0.3.0"][i][k])), base = m(s.map(r => r.points["0.3.0"][i].butter)), v = s.map(r => 100 * (r.points[n][i].butter - r.points["0.3.0"][i].butter) / base), c = m(v), se = 2 * Math.sqrt(m(v.map(x => (x - c) ** 2)) / (v.length - 1)); return `${d("score").toFixed(1)} ${c.toFixed(1)}±${se.toFixed(1)}`.padStart(24); }).join("")); }); };
export { rows, qs };
const natural = () => false;
