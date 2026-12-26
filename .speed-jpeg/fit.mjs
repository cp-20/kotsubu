import { readFileSync } from "node:fs";
const dir = ".speed-jpeg/fit/build/", geo = v => Math.exp(v.reduce((s, x) => s + Math.log(x), 0) / v.length);
const old = [[1750, 5900, 29, 590], [1770, 5900, 24, 830]];
for (const scale of [0, 1]) {
    const data = [];
    for (const x of ["large-360", "large-700", "photos-80", "photos-160"]) {
        const c = JSON.parse(readFileSync(`${dir}c-${x}.json`)), f = JSON.parse(readFileSync(`${dir}f-${x}.json`));
        for (const r of f.rows) { const k = c[r.id]; if (k.scale === scale && k.c[0]) data.push({ id: x + r.id, d: (geo(r.ms[1]) - geo(r.ms[0])) * 1e6 * 64, t: geo(r.ms[0]) * 1e6 * 64, v: [k.c[0], k.c[1], -k.c[3], -k.c[4]] }); }
    }
    // Weighted least squares with an own constant for the tables; the weight is 1 / time
    const solve = rows => { const m = 5, A = Array.from({ length: m }, () => Array(m + 1).fill(0)); for (const r of rows) { const w = r.w / r.t ** 2, z = [...r.v, 1e4]; for (let i = 0; i < m; i++) { for (let j = 0; j < m; j++) A[i][j] += w * z[i] * z[j]; A[i][m] += w * z[i] * r.d; } }
        for (let i = 0; i < m; i++) { let p = i; for (let k = i; k < m; k++) if (Math.abs(A[k][i]) > Math.abs(A[p][i])) p = k; [A[i], A[p]] = [A[p], A[i]]; for (let k = 0; k < m; k++) if (k !== i) { const q = A[k][i] / A[i][i]; for (let j = i; j <= m; j++) A[k][j] -= q * A[i][j]; } } return A.map((r, i) => r[m] / r[i]); };
    data.forEach(r => r.w = 1); let s;
    for (let n = 0; n < 30; n++) { s = solve(data); for (const r of data) { const e = ([...r.v, 1e4].reduce((a, x, i) => a + x * s[i], 0) - r.d) / r.t; r.e = e; r.w = 1 / Math.max(.01, Math.abs(e)); } }
    const abs = data.map(r => Math.abs(r.e)).sort((a, b) => a - b);
    console.log("scale", scale, data.length, "files; round, repeated, bit, block, tables(×1e4):", s.map(x => x.toFixed(1)).join(" "), "| error median", (100 * abs[abs.length >> 1]).toFixed(2), "% p90", (100 * abs[Math.floor(.9 * abs.length)]).toFixed(2), "%");
    const cut = (name, coef) => { const wrong = data.filter(r => { const g = r.v.reduce((a, x, i) => a + x * coef[i], 0); return (g > 0) !== (r.d > 0) && Math.abs(r.d / r.t) > .02; }); console.log("  ", name, "wrong for", wrong.length, wrong.slice(0, 12).map(r => r.id + " " + (100 * r.d / r.t).toFixed(1)).join(", ")); };
    cut("old", old[scale]); cut("new", s.slice(0, 4)); for (const k of [1.04, 1.08, 1.12]) cut("rounds × " + k, old[scale].map((x, i) => i ? x : x * k));
    const p = data.find(r => r.id === "large-360large/013"); if (p) console.log("   013: real", (p.d / 64e6).toFixed(2), "ms, old", (p.v.reduce((a, x, i) => a + x * old[scale][i], 0) / 64e6).toFixed(2), "new", (p.v.reduce((a, x, i) => a + x * s[i], 0) / 64e6).toFixed(2), p.v.join(" "));
}
