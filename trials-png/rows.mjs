// rows.mjs VERSIONS PNG...: the time for groups of four rows, for each version in turns
import { readFileSync } from "node:fs"; import { createRequire } from "node:module";
const [versions, ...files] = process.argv.slice(2), require = createRequire(import.meta.url), names = versions.split(",");
const m = await Promise.all(names.map(n => require(`${process.cwd()}/build/inf/rows${n}.cjs`)())), sum = {};
for (const f of files) {
    const d = readFileSync(f), parts = [], w = d.readUInt32BE(16), h = d.readUInt32BE(20), step = d[25] === 2 ? 3 : 4;
    if (d[24] !== 8 || (d[25] !== 2 && d[25] !== 6) || d[28] || w > 8192) continue;
    for (let at = 8; at + 12 <= d.length;) { const n = d.readUInt32BE(at); if (d.toString("latin1", at + 4, at + 8) === "IDAT") parts.push(d.subarray(at + 8, at + 8 + n)); at += 12 + n; }
    const z = Buffer.concat(parts), at = m.map(e => { const p = e._malloc(z.length + 64); e.HEAPU8.set(z, p); e._unpack(p, z.length, h * (1 + w * step)); return e._malloc(4); });
    for (const filter of [3, 4]) {
        const checks = m.map((e, i) => e._undo(w, step, filter, 1, at[i])), rows = m[0].HEAPU32[at[0] >> 2], best = m.map(() => 1e9);
        if (new Set(checks).size > 1) console.log("DIFFERENT", f, filter, w, checks.join(" "));
        if (!rows) continue;
        for (let i = 0; i < 12; i++) m.forEach((e, k) => { const t = performance.now(); e._undo(w, step, filter, 0, at[k]); best[k] = Math.min(best[k], performance.now() - t); });
        const s = sum[`${step === 3 ? "RGB" : "RGBA"} ${filter === 3 ? "average" : "Paeth"}`] ??= { pixels: 0, time: m.map(() => 0) };
        s.pixels += rows * w; best.forEach((b, k) => { s.time[k] += b; });
    }
}
for (const [k, s] of Object.entries(sum)) console.log(k.padEnd(14), (s.pixels / 1e6).toFixed(1), "MP, ns for each pixel:", s.time.map((t, i) => `${names[i]}: ${(t * 1e6 / s.pixels).toFixed(2)}`).join("  "));
