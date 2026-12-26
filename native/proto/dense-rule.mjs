// The changes against 0.3.0 with a rule for the places, by range of the shorter side: bytes, score, butteraugli. "!" = worse than one, "!!" = than two standard errors
import { rows, qs, limits } from "./dense-show.mjs";
const place = q => { const x = q / 100, c = x < .75 ? x * 2 / 3 : 2 * x - 1; return Math.floor(127 * (1 - Math.cbrt(c))); }, h = p => p < 9 ? 0 : p < 13 ? 1 : 2;
export const rules = { h: p => h(p),
    a: (p, s) => p < 9 ? 0 : p < 13 ? +(s >= 160) : 1 + (s >= 160) + (s >= 640) + (p < 23),
    b: (p, s) => p < 9 ? 0 : p < 13 ? 1 : 1 + (s >= 160) + (s >= 640) + (p < 23),
    d: (p, s) => p < 9 ? 0 : p < 13 ? +(s >= 160) : 1 + (s >= 160) + (s >= 640) + (p >= 15 && p < 23),
    e: (p, s) => p < 9 ? 0 : p < 13 ? +(s >= 160) : 1 + (s >= 160) + (s >= 640) + (s >= 320 && p >= 15 && p < 23),
    c: (p, s) => p < 9 ? 0 : p < 13 ? +(s >= 112) : 1 + (s >= 112) + (s >= 640) + (p < 23 && s >= 160) };
const names = { "-1": "-1", 0: "h", 1: "+1", 2: "+2", 3: "+3", 4: "+4" }, m = l => l.reduce((a, b) => a + b, 0) / l.length, se = l => { const c = m(l); return Math.sqrt(m(l.map(x => (x - c) ** 2)) / (l.length - 1)); };
for (const which of process.argv.slice(2)) { const rule = rules[which];
    for (const s of [20, 200, 400, 800]) for (let q = 2; q < 100; q++) { const a = place(q - 1) + rule(place(q - 1), s), b = place(q) + rule(place(q), s); if (b > a) console.log("not monotonic at", s, q); }
    for (const g of ["photos", "large", "screens", "drawings"]) { console.log(`\n${which}: ${g}`.padEnd(15) + qs.map(q => ("Q" + q).padStart(17)).join(""));
        limits.forEach((low, i) => { const s = rows.filter(r => r.group === g && r.side >= low && r.side < (limits[i + 1] ?? Infinity)); if (s.length < 6) return;
            console.log(`${low}.. ${s.length}`.padEnd(14) + qs.map((q, i) => { const at = r => r.points[names[rule(place(q), r.side) - h(place(q))]][i], old = r => r.points["0.3.0"][i];
                const x = s.map(r => at(r).score - old(r).score), y = s.map(r => at(r).butter - old(r).butter), base = m(s.map(r => old(r).butter)), mark = Math.max(-m(x) / se(x), m(y) / se(y));
                return `${(100 * (m(s.map(r => at(r).bytes / old(r).bytes)) - 1)).toFixed(1)} ${m(x).toFixed(1)} ${(100 * m(y) / base).toFixed(1)}${mark > 2 ? "!!" : mark > 1 ? "!" : ""}`.padStart(17); }).join("")); }); } }
