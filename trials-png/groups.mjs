// groups.mjs PNG...: how many rows go through the kernels for four, two and one row (no ring), and with which filters
import { readFileSync } from "node:fs"; import { inflateSync } from "node:zlib";
const sum = {}; let all = 0; const runs = {};
for (const f of process.argv.slice(2)) {
    const d = readFileSync(f), parts = []; const w = d.readUInt32BE(16), h = d.readUInt32BE(20), depth = d[24], type = d[25], step = [1, 0, 3, 1, 2, 0, 4][type];
    if (depth !== 8 || step < 3) continue;
    for (let at = 8; at + 12 <= d.length;) { const n = d.readUInt32BE(at); if (d.toString("latin1", at + 4, at + 8) === "IDAT") parts.push(d.subarray(at + 8, at + 8 + n)); at += 12 + n; }
    const z = inflateSync(Buffer.concat(parts)), own = {}; let one = 0; all += h * w;
    const add = (k, n) => { sum[k] = (sum[k] ?? 0) + n * w; own[k] = (own[k] ?? 0) + n; };
    for (let y = 0; y < h;) { const a = z[y * (1 + w * step)]; let n = 1; if (a >= 3) while (n < 4 && y + n < h && z[(y + n) * (1 + w * step)] === a) n++; if (n === 3) n = 2; add("NSUAP"[a] + (a >= 3 ? n : ""), n); y += n; }
    if (process.env.EACH) console.log(f.split("/").pop(), Object.entries(own).sort((a, b) => b[1] - a[1]).map(([k, n]) => `${k} ${(100 * n / h).toFixed(0)}%`).join(" "));
}
console.log(process.env.TITLE ?? "", Object.entries(sum).sort((a, b) => b[1] - a[1]).map(([k, n]) => `${k} ${(100 * n / all).toFixed(1)}%`).join(" "));
