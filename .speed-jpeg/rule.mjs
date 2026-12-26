import { readFileSync, existsSync } from "node:fs"; import { resolve } from "node:path";
const [dir, ...parts] = process.argv.slice(2), geo = v => Math.exp(v.reduce((s, x) => s + Math.log(x), 0) / v.length);
const news = [[1500, 3000, 0, 26, 520], [1560, 3700, 0, 23, 640], [1950, 6200, 720, 39, 740], [2350, 3200, 330, 45, 530]];
const old = [[1750, 5900, 0, 29, 590], [1770, 5900, 0, 24, 830], [2140, 9800, 270, 36, 400], [3200, 5300, 630, 50, 590]];
const { pictures } = await import(resolve("bench/pictures.mjs")), size = Object.fromEntries(pictures.map(p => [p.id, p.bytes ?? p.size]));
const rows = {};
for (const w of [200, 360, 720]) { const c = JSON.parse(readFileSync(`${dir}/out-2/c-${w}.json`)); for (const part of parts) for (const r of JSON.parse(readFileSync(`${dir}/out-${part}/f-${w}.json`)).rows) { const k = c[r.id]; if (k.c[4]) ((rows[w + ":" + r.id] ??= { id: w + ":" + r.id, k, d: [], t: geo(r.ms[0]) }).d.push(100 * geo(r.ms[1]) / geo(r.ms[0]) - 100)); } }
const mean = v => v.reduce((a, b) => a + b, 0) / v.length, loss = (r, t) => { const [a, b, o, bits, n] = r.k.c, s = t[r.k.scale]; return a * s[0] + b * s[1] + o * s[2] - bits * s[3] - n * s[4]; }, all = Object.values(rows);
for (const r of all) { r.m = mean(r.d); r.per = r.k.c[3] / 8 / r.k.c[4]; }
console.log("bytes of a block, the longest:", all.filter(r => r.k.scale >= 2 && r.per > 24).sort((a, b) => b.per - a.per).map(r => `${r.id} ${r.per.toFixed(0)} (${r.m.toFixed(1)} %)`).join(", "));
for (const [name, t] of [["old", old], ["new", news]]) { const end = all.filter(r => loss(r, t) > 0), keep = all.filter(r => loss(r, t) <= 0);
    console.log(name, "ends:", end.map(r => `${r.id} ${r.m.toFixed(1)}`).join(", ")); console.log("   keeps, slower:", keep.filter(r => r.m > .7).map(r => `${r.id} ${r.m.toFixed(1)} (${r.t.toFixed(1)} ms, ${r.k.c[4]} blocks, ${(loss(r, t) / 64e3).toFixed(0)} µs)`).join(", ")); }
