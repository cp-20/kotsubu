// filters.mjs PNG...: how many rows have which filter, and how pairs of rows go together (as decode_rows takes them)
import { readFileSync } from "node:fs"; import { inflateSync } from "node:zlib";
const sum = {}; let pixels = 0;
for (const f of process.argv.slice(2)) {
    const d = readFileSync(f), parts = []; const w = d.readUInt32BE(16), h = d.readUInt32BE(20), depth = d[24], type = d[25];
    for (let at = 8; at + 12 <= d.length;) { const n = d.readUInt32BE(at); if (d.toString("latin1", at + 4, at + 8) === "IDAT") parts.push(d.subarray(at + 8, at + 8 + n)); at += 12 + n; }
    const z = inflateSync(Buffer.concat(parts)), stride = 1 + Math.ceil(w * depth * [1, 0, 3, 1, 2, 0, 4][type] / 8), kind = depth === 8 && (type === 2 || type === 6) ? (type === 2 ? "RGB " : "RGBA ") : "other ";
    pixels += w * h;
    for (let y = 0; y < h; y++) { const a = z[y * stride], b = y + 1 < h ? z[(y + 1) * stride] : 9; let k = "NSUAP"[a]; if (a >= 3 && b === a) { k += k; y++; sum[kind + k] = (sum[kind + k] ?? 0) + w; } else if (a >= 3 && b >= 3 && b < 9) k += "NSUAP"[b] + " mixed"; sum[kind + k] = (sum[kind + k] ?? 0) + w; }
}
const all = Object.values(sum).reduce((a, b) => a + b, 0);
console.log(process.env.TITLE, process.argv.length - 2, "files,", (pixels / 1e6).toFixed(1), "MP:", Object.entries(sum).sort((a, b) => b[1] - a[1]).map(([k, v]) => `${k} ${(100 * v / all).toFixed(1)}%`).join(", "));
