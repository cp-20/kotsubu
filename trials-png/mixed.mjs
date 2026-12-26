// mixed.mjs FOLDER...: times for each pattern of four rows, and for the filters of whole pictures with different choices
import { readFileSync, readdirSync } from "node:fs"; import { inflateSync } from "node:zlib"; import { createRequire } from "node:module";
const m = await createRequire(import.meta.url)(process.cwd() + "/build/mixed/mixed.cjs")(); const ALL = 0x7ffe;
const load = f => { const d = readFileSync(f), parts = [], w = d.readUInt32BE(16), h = d.readUInt32BE(20), step = d[25] === 2 ? 3 : 4; if (d[24] !== 8 || (d[25] !== 2 && d[25] !== 6) || d[28] || w > 8192) return;
    for (let at = 8; at + 12 <= d.length;) { const n = d.readUInt32BE(at); if (d.toString("latin1", at + 4, at + 8) === "IDAT") parts.push(d.subarray(at + 8, at + 8 + n)); at += 12 + n; }
    return { w, h, type: d[25], step, z: inflateSync(Buffer.concat(parts)) }; };
const time = (ways, rounds) => { const best = ways.map(() => 1e9); for (let i = 0; i < rounds; i++) ways.forEach((w, k) => { const t = performance.now(); m._undo(w, 0); best[k] = Math.min(best[k], performance.now() - t); }); return best; };
const folders = process.argv.slice(2), first = load(`${folders[0]}/${readdirSync(folders[0])[1]}`); console.log("pattern test:", first.w, "x", first.h, "RGB" + (first.type === 6 ? "A" : ""));
let good = 0; const text = [];
for (let warm = 0; warm < 2; warm++) for (let p = 1; p < 15; p++) { const { w, h, type, step, z } = first, high = h & ~3, at = m._begin(w, high, type); m.HEAPU8.set(z.subarray(0, high * (1 + w * step)), at); for (let y = 0; y < high; y++) m.HEAPU8[at + y * (1 + w * step)] = p >> y % 4 & 1 ? 3 : 4;
    if (m._undo(0, 1) !== m._undo(ALL, 1)) console.log("DIFFERENT", p); const t = time([0, ALL], 25).map(v => v * 1e6 / w / high); if (warm) { text.push(`${[0, 1, 2, 3].map(k => p >> k & 1 ? "A" : "P").join("")} ${t[0].toFixed(2)}/${t[1].toFixed(2)}`); if (t[1] < t[0] * .97) good |= 1 << p; } }
console.log("ns per pixel now/together:", text.join("  ")); console.log("better together: 0x" + good.toString(16));
for (const folder of folders) { const sum = [0, 0, 0], mix = {}; let pixels = 0, files = 0;
    for (const f of readdirSync(folder)) { const d = load(`${folder}/${f}`); if (!d) continue; const { w, h, type, step, z } = d, at = m._begin(w, h, type); m.HEAPU8.set(z.subarray(0, h * (1 + w * step)), at); files++; pixels += w * h;
        const s = [0, ALL, good].map(k => m._undo(k, 1)); if (s[0] !== s[1] || s[0] !== s[2]) console.log("DIFFERENT", f); time([0, ALL, good], 9).forEach((t, k) => { sum[k] += t; });
        for (let y = 0; y < h;) { const g = k => z[(y + k) * (1 + w * step)]; let n = 1, k = "NSUAP"[g(0)]; if (g(0) >= 3) { if (y + 3 < h && g(1) >= 3 && g(2) >= 3 && g(3) >= 3) { n = 4; k = g(1) === g(0) && g(2) === g(0) && g(3) === g(0) ? k + "4" : "mixed4"; } else if (y + 1 < h && g(1) === g(0)) { n = 2; k += "2"; } else k += "1"; } mix[k] = (mix[k] ?? 0) + n * w; y += n; } }
    const all = Object.values(mix).reduce((a, b) => a + b, 0); console.log(folder.split("/").pop().padEnd(16), files, "files", (pixels / 1e6).toFixed(1), "MP; ms per file: now", (sum[0] / files).toFixed(3), " always", (sum[1] / files).toFixed(3), " if better", (sum[2] / files).toFixed(3), "|", Object.entries(mix).sort((a, b) => b[1] - a[1]).map(([k, n]) => `${k} ${(100 * n / all).toFixed(0)}%`).join(" ")); }
