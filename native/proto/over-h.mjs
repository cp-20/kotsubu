// over-h.mjs: what the rule for sizes brings over h, by width and group, each measured directly against h
import { readFileSync, readdirSync } from "node:fs";
import { rules } from "./dense-rule.mjs";
const { difference } = await import(process.env.HOME + "/.local/share/kotsubu-workers/tools/rate-show.mjs");
const R = process.env.HOME + "/.local/share/kotsubu-workers/reports/gha/", m = l => l.reduce((a, b) => a + b, 0) / l.length, med = l => l.toSorted((a, b) => a - b)[l.length >> 1], se = l => { const c = m(l); return Math.sqrt(m(l.map(x => (x - c) ** 2)) / (l.length - 1)); };
const place = q => { const x = q / 100, c = x < .75 ? x * 2 / 3 : 2 * x - 1; return Math.floor(127 * (1 - Math.cbrt(c))); }, h = p => p < 9 ? 0 : p < 13 ? 1 : 2, name = k => k ? (k > 0 ? "+" : "") + k : "h";
const rows = [];
for (const d of readdirSync(R).filter(d => /^5b159421-(dense|check|valid)-/.test(d))) for (const o of readdirSync(R + d).filter(o => o.startsWith("out-"))) for (const f of readdirSync(`${R}${d}/${o}`).filter(f => /^(dense|check)-.*json$/.test(f))) for (const r of JSON.parse(readFileSync(`${R}${d}/${o}/${f}`))) {
    const side = Math.min(r.w, r.h), now = r.points.h.map((p, i) => { const k = rules.e(place(p.q), side) - h(place(p.q)); return d.includes("dense") ? r.points[name(k)]?.[i] : d.includes("valid") || d.includes("check") && side >= 320 ? r.points.new[i] : undefined; });
    if (now.every(Boolean)) rows.push({ d: d.slice(9, 14), width: +/-(\d+)/.exec(f)[1], group: r.group, id: r.id, w: r.w, h: r.h, side, old: r.points["0.3.0"], base: r.points.h, now });
}
const pct = v => (v >= 0 ? "+" : "") + v.toFixed(1), Q = [60, 75, 80, 85, 90];
for (const g of ["photos", "large", "screens", "drawings"]) { console.log(`\n${g}`.padEnd(20) + "side>=320  same quality: score, butter |" + Q.map(q => `Q${q}: bytes, score, butter over h`.padStart(34)).join(""));
    for (const w of [...new Set(rows.map(r => r.width))].sort((a, b) => a - b)) { const s = rows.filter(r => r.group === g && r.width === w); if (s.length < 5) continue;
        const same = k => m(s.map(r => difference(r.base, r.now, p => k === "score" ? p.score : -p.butter)).filter(Number.isFinite));
        console.log(`${w} (${s.length})`.padEnd(19) + String(s.filter(r => r.side >= 320).length).padStart(6) + `${pct(same("score"))} ${pct(same("butter"))}`.padStart(29) + " |" + Q.map(q => { const i = s[0].base.findIndex(p => p.q === q); return i < 0 ? "".padStart(34) : `${pct(100 * (m(s.map(r => r.now[i].bytes / r.base[i].bytes)) - 1))} ${pct(m(s.map(r => r.now[i].score - r.base[i].score)))} ${pct(100 * (m(s.map(r => r.now[i].butter)) / m(s.map(r => r.base[i].butter)) - 1))}`.padStart(34); }).join("")); } }
