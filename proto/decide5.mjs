// Rules for the way of a picture, against the best of the three
import { readFileSync } from "node:fs";
const D = process.env.D, rows = [];
for (const n of [64, 100, 128, 200, 360, 500, 1000]) for (const l of readFileSync(`${D}/${n}.tsv`, "utf8").trim().split("\n")) {
    const c = l.split("\t"), v = c.slice(2).map(Number);
    rows.push({ width: n, id: c[1], g: c[1].split("/")[0], w: v[0], h: v[1], kind: v[2], depth: v[3], pal: v[5], pal8: v[6], rate: v[7], s: { n: v[8], g: v[9], e: v[10] }, t: { n: v[11], g: v[12], e: v[13] }, m: { n: v[14], e: v[15] } });
}
const least = t => Object.keys(t).reduce((a, b) => t[b] < t[a] ? b : a), SMALL = 16384;
const now = (r, x = {}) => {
    const area = r.w * r.h, narrow = r.w < 64, { lo = 870, hi = 1208, tall = 256, from = 800, to = 1100, each = false, big = SMALL } = x, G = x.G ?? "g";
    if (area <= big) return r.rate > lo && r.rate < hi ? (r.m.e < r.m.n ? "e" : "n") : r.rate < 1024 ? "n" : "e";
    if (narrow || r.h < tall) return r.rate < 1024 ? "n" : G;
    if (r.rate < from) return "n"; if (r.rate >= to) return G;
    return least(each ? r.t : { n: r.t.n, g: r.t.g });
};
const two = (r, x = {}) => { const { lo = 870, hi = 1208, tall = 256, from = 800, to = 1100 } = x; if (r.w * r.h <= SMALL) return now(r); if (r.w < 64 || r.h < tall) return r.rate < (x.mid ?? 1024) ? "n" : "e"; return r.rate < from ? "n" : r.rate >= to ? "e" : r.t.n < r.t.e ? "n" : "e"; };
export const rules = {
    now, "TWO": r => two(r), "TWO mid 950": r => two(r, { mid: 950 }), "TWO mid 1100": r => two(r, { mid: 1100 }), "TWO tall 128": r => two(r, { tall: 128 }), "TWO from 700": r => two(r, { from: 700 }), "TWO from 500": r => two(r, { from: 500 }), "TWO 500-1300": r => two(r, { from: 500, to: 1300 }), "TWO tall 128 500-1300": r => two(r, { from: 500, to: 1300, tall: 128 }), "TWO 800-1300": r => two(r, { to: 1300 }), "groups→each": r => now(r, { G: "e" }), "each in trial": r => now(r, { each: true }), "each in trial, from 300": r => now(r, { each: true, from: 300 }), "trial from 300": r => now(r, { from: 300 }), "each, from 600": r => now(r, { each: true, from: 600 }), "small 700": r => now(r, { lo: 700 }), "trial from 700": r => now(r, { from: 700 }), "each, from 700": r => now(r, { each: true, from: 700 }), "each, from 500": r => now(r, { each: true, from: 500 }), "trial from 0": r => now(r, { from: 0, each: true }),
    "tall 128": r => now(r, { tall: 128, each: true }), "small 600": r => now(r, { lo: 600 }), "small 400": r => now(r, { lo: 400 }), "small 0": r => now(r, { lo: 0 }), "small 32768": r => now(r, { big: 32768 }), "small 66000": r => now(r, { big: 66000 }), best: r => least(r.s), "best n/g": r => least({ n: r.s.n, g: r.s.g }), "best n/e": r => least({ n: r.s.n, e: r.s.e }),
};
const own = rows.filter(r => r.kind !== 3 - 3 && r.s.n && r.w > 4 && r.h > 1 && !(r.pal));
const groups = [...new Set(rows.map(r => r.g))];
if (process.argv[2] === "table") for (const w of [64, 100, 128, 200, 360, 500, 1000]) { console.log(w, "px", groups.map(g => `${g} ${own.filter(r => r.width === w && r.g === g).length}`).join(", "));
    for (const [name, f] of Object.entries(rules)) console.log(" ", name.padEnd(24), groups.map(g => { const l = own.filter(r => r.width === w && r.g === g); const d = l.map(r => 100 * Math.log(r.s[f(r)] / r.s[now(r)])); return `${(d.reduce((a, b) => a + b, 0) / l.length).toFixed(2).padStart(6)} (${Math.max(...d).toFixed(0)})`; }).join("  ")); }
export { rows, own, least };
