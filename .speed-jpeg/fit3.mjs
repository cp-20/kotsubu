// The limits of the lanes: node fit3.mjs FOLDER PART...
import { readFileSync } from "node:fs";
const [dir, ...parts] = process.argv.slice(2), geo = v => Math.exp(v.reduce((s, x) => s + Math.log(x), 0) / v.length);
const old = [[1750, 5900, 0, 29, 590], [1770, 5900, 0, 24, 830], [2140, 9800, 270, 36, 400], [3200, 5300, 630, 50, 590]];
for (const part of parts) for (const scale of [0, 1, 2, 3]) {
    const data = [];
    for (const w of [200, 360, 720]) { const c = JSON.parse(readFileSync(`${dir}/out-2/c-${w}.json`)), f = JSON.parse(readFileSync(`${dir}/out-${part}/f-${w}.json`));
        for (const r of f.rows) { const k = c[r.id]; if (k.scale === scale && k.c[4]) data.push({ id: w + ":" + r.id, d: (geo(r.ms[1]) - geo(r.ms[0])) * 64e6, t: geo(r.ms[0]) * 64e6, v: [k.c[0], k.c[1], k.c[2], -k.c[3], -k.c[4]] }); } }
    const use = scale < 2 ? [0, 1, 3, 4] : [0, 1, 2, 3, 4], m = use.length + 1, vec = r => [...use.map(i => r.v[i]), 1e6];
    const solve = rows => { const A = Array.from({ length: m }, () => Array(m + 1).fill(0)); for (const r of rows) { const w = r.w / r.t ** 2, z = vec(r); for (let i = 0; i < m; i++) { for (let j = 0; j < m; j++) A[i][j] += w * z[i] * z[j]; A[i][m] += w * z[i] * r.d; } }
        for (let i = 0; i < m; i++) { let p = i; for (let k = i; k < m; k++) if (Math.abs(A[k][i]) > Math.abs(A[p][i])) p = k; [A[i], A[p]] = [A[p], A[i]]; for (let k = 0; k < m; k++) if (k !== i) { const q = A[k][i] / A[i][i]; for (let j = i; j <= m; j++) A[k][j] -= q * A[i][j]; } } return A.map((r, i) => r[m] / r[i]); };
    data.forEach(r => r.w = 1); let s; for (let n = 0; n < 30; n++) { s = solve(data); for (const r of data) { r.e = (vec(r).reduce((a, x, i) => a + x * s[i], 0) - r.d) / r.t; r.w = 1 / Math.max(.01, Math.abs(r.e)); } }
    const abs = data.map(r => Math.abs(r.e)).sort((a, b) => a - b), full = [0, 0, 0, 0, 0]; use.forEach((i, j) => full[i] = s[j]);
    console.log(readFileSync(`${dir}/out-${part}/cpu.txt`, "utf8").replace(/Model name: */, "").trim(), "scale", scale, data.length, "files; round, stop, odd, bit, block:", full.map(x => x.toFixed(0)).join(" "), "start", (s.at(-1) / 64).toFixed(1), "µs | error median", (100 * abs[abs.length >> 1]).toFixed(1), "% p90", (100 * abs[Math.floor(.9 * abs.length)]).toFixed(1), "%");
    const slow = data.filter(r => r.d / r.t > .01).sort((a, b) => b.d / b.t - a.d / a.t), gain = r => r.v.reduce((a, x, i) => a + x * old[scale][i], 0);
    console.log("   slower with lanes:", slow.length, slow.slice(0, 14).map(r => `${r.id} ${(100 * r.d / r.t).toFixed(1)}${gain(r) > 0 ? "*" : ""}`).join(", ") || "none", "| total", (100 * data.reduce((a, r) => a + r.d, 0) / data.reduce((a, r) => a + r.t, 0)).toFixed(1), "%");
    console.log("   the old rule ends lanes for", data.filter(r => gain(r) > 0).map(r => `${r.id} ${(100 * r.d / r.t).toFixed(1)}`).slice(0, 14).join(", "));
}
