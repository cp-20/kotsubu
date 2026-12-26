// dense-show.mjs: for each range of the shorter side and each quality: the changes against 0.3.0 at the same number, and how many places more than h each group allows
import { readFileSync, readdirSync } from "node:fs";
const R = process.env.HOME + "/.local/share/kotsubu-workers/reports/gha/", d = readdirSync(R).filter(d => d.startsWith("5b159421-dense-")).at(-1), rows = [];
for (const o of readdirSync(R + d).filter(o => o.startsWith("out-"))) for (const f of readdirSync(`${R}${d}/${o}`).filter(f => f.startsWith("dense-"))) for (const r of JSON.parse(readFileSync(`${R}${d}/${o}/${f}`))) rows.push({ ...r, width: +/dense-(\d+)/.exec(f)[1], side: Math.min(r.w, r.h) });
const names = ["-1", "h", "+1", "+2", "+3", "+4"], qs = rows[0].points.h.map(p => p.q), m = l => l.reduce((a, b) => a + b, 0) / l.length, se = l => { const c = m(l); return Math.sqrt(m(l.map(x => (x - c) ** 2)) / (l.length - 1)); };
// A picture that is seen at two widths and has the same size counts once.
const seen = new Set(), all = rows.filter(r => { const k = [r.group, r.id, r.w, r.h].join(); return !seen.has(k) && seen.add(k); }), limits = (process.env.LIMITS ?? "0,80,112,160,224,320,480,640").split(",").map(Number), Z = +(process.env.Z ?? 1);
export { all as rows, qs, names, limits };
if (process.argv[1].endsWith("dense-show.mjs")) for (const g of ["photos", "large", "screens", "drawings"]) {
    console.log("\n" + g.padEnd(10) + "n".padStart(4) + qs.map(q => ("Q" + q).padStart(9)).join("") + "  most places (score, butteraugli); below: mean change at h");
    limits.forEach((low, i) => { const s = all.filter(r => r.group === g && r.side >= low && r.side < (limits[i + 1] ?? Infinity)); if (s.length < 6) return;
        const dif = (n, i, k) => s.map(r => r.points[n][i][k] - r.points["0.3.0"][i][k]), most = (i, test) => { let k = -2; for (const n of names) if (test(n, i)) k++; else break; return k === -2 ? "x" : k; };
        console.log(`${low}..`.padEnd(10) + String(s.length).padStart(4) + qs.map((_, i) => `${most(i, n => { const l = dif(n, i, "score"); return m(l) + Z * se(l) >= 0; })} ${most(i, n => { const l = dif(n, i, "butter"); return m(l) - Z * se(l) <= 0; })}`.padStart(9)).join(""));
        console.log(" ".repeat(14) + qs.map((_, i) => `${m(dif("h", i, "score")).toFixed(1)}/${(100 * m(dif("h", i, "butter")) / m(s.map(r => r.points["0.3.0"][i].butter))).toFixed(1)}`.padStart(9)).join("")); }); }
