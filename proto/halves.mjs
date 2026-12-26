import { readFileSync } from "node:fs";
const all = process.argv.slice(2).flatMap(f => readFileSync(f, "utf8").trim().split("\n").map(l => { const c = l.split("\t"), n = c.slice(4).map(Number); return { odd: +c[1].match(/(\d+)\./)[1] % 2, group: c[1].split("/")[0], h: +c[3], rate: n[1], none: n[2], some: n[3], t: [n[10], n[11]] }; }));
const chosen = (r, [tall, middle, lo, hi]) => (r.h < tall ? r.rate < middle : r.rate < lo || r.rate < hi && r.t[0] < r.t[1]) ? r.none : r.some;
const mean = (rows, p) => { const by = {}; for (const r of rows) { const g = by[r.group] ??= [0, 0]; g[0] += Math.log(chosen(r, p) / r.some); g[1]++; } return Object.fromEntries(Object.entries(by).map(([g, [s, n]]) => [g, 100 * s / n])); };
const text = m => Object.entries(m).map(([g, v]) => `${g} ${v.toFixed(2)}`).join(" "), mine = [256, 1024, 800, 1100];
const list = []; for (const a of [0, 128, 256, 400, 512, 700]) for (const b of [942, 980, 1024, 1060]) for (const c of [700, 750, 800, 850, 900]) for (const d of [1024, 1045, 1100, 1150]) list.push([a, b, c, d]);
const cost = m => (m.photos * 2 + m.large * 2 + m.screens + (m["screens-webp"] ?? 0) + m.drawings) + 20 * (Math.max(0, m.photos) + Math.max(0, m.large));
for (const half of [0, 1]) { const fit = all.filter(r => r.odd === half), other = all.filter(r => r.odd !== half); console.log(half ? "odd " : "even", "final rule:", text(mean(fit, mine)));
    const best = list.map(p => [cost(mean(fit, p)), p]).sort((x, y) => x[0] - y[0])[0][1]; console.log("   best for it:", best.join(" "), "→ on the other half:", text(mean(other, best))); }
