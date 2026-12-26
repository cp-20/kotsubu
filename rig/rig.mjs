// node rig.mjs RAW WAY ROUNDS NAME=MODULE.mjs...: bytes and times of the encoders on raw pictures, in turns. The first one is what the others are compared with.
import { readFileSync } from "node:fs"; import { resolve } from "node:path"; import { cpus } from "node:os"; import { createRequire } from "node:module";
const [folder, way, rounds, ...mods] = process.argv.slice(2), check = process.env.CHECK && createRequire(process.cwd() + "/")("sharp");
const m = []; for (const x of mods) { const [name, file] = x.split("="); m.push([name, await (await import(resolve(file))).default()]); }
const list = readFileSync(folder + "/list.txt", "utf8").trim().split("\n").map(l => { const [id, g, w, h, colors, m4, m6] = l.split(" "); return { id, g, w: +w, h: +h, colors: +colors, m4: +m4, m6: +m6 }; });
const groups = new Map();
for (const p of list) {
    if (process.env.GROUP && !process.env.GROUP.split(",").includes(p.g) || process.env.KIND && (process.env.KIND === "palette") !== p.colors <= 256) continue;
    const bytes = readFileSync(folder + "/" + p.id), r = [];
    for (const [, e] of m) { const at = e._malloc(bytes.length); e.HEAPU8.set(bytes, at); r.push({ at, size: 0, best: Infinity }); }
    for (let k = 0; k < +rounds; k++) for (let q = 0; q < m.length; q++) { const j = (q + k) % m.length, e = m[j][1], t = performance.now(); r[j].size = e._size_of(r[j].at, p.w, p.h, +way); r[j].best = Math.min(r[j].best, performance.now() - t); }
    if (check && r.every(x => x.size > 0)) for (const [j, [name, e]] of m.entries()) {
        const d = e._data(), size = r[j].size, body = Buffer.from(e.HEAPU8.subarray(d, d + size)), pad = size & 1, file = Buffer.alloc(20 + size + pad); file.write("RIFF"); file.writeUInt32LE(12 + size + pad, 4); file.write("WEBPVP8L", 8); file.writeUInt32LE(size, 16); body.copy(file, 20);
        try { const back = await check(file).ensureAlpha().raw().toBuffer(); for (let i = 0; i < back.length; i += 4) if (back[i] !== bytes[i + 2] || back[i + 1] !== bytes[i + 1] || back[i + 2] !== bytes[i] || back[i + 3] !== bytes[i + 3]) { console.log("WRONG", name, p.id, i / 4 % p.w, i / 4 / p.w | 0); break; } } catch (x) { console.log("BAD", name, p.id, size, String(x).slice(0, 80)); }
    }
    for (const [j, [, e]] of m.entries()) e._free(r[j].at);
    if (process.env.V) console.log(p.id, p.w + "x" + p.h, p.colors, "m4", p.m4, "m6", p.m6, "|", r.map((x, j) => `${m[j][0]} ${x.size + 20} ${x.best.toFixed(2)}`).join(" | "));
    const g = groups.get(p.g) ?? { n: 0, m4: 0, m6: 0, r: m.map(() => ({ size: 0, ms: 0 })) }; groups.set(p.g, g); g.n++; g.m4 += p.m4; g.m6 += p.m6; r.forEach((x, j) => { g.r[j].size += x.size + 20; g.r[j].ms += x.best; });
}
console.log("CPU", cpus()[0].model);
for (const [g, x] of groups) x.r.forEach((y, j) => console.log("RIG", g.padEnd(9), String(x.n).padStart(3), m[j][0].padEnd(14), String(y.size).padStart(9), (100 * (y.size / x.r[0].size - 1)).toFixed(2).padStart(7) + " %", "| m4", (100 * (y.size / x.m4 - 1)).toFixed(1), "m6", (100 * (y.size / x.m6 - 1)).toFixed(1), "|", (y.ms / x.n).toFixed(3), "ms", (y.ms / x.n - x.r[0].ms / x.n).toFixed(3)));
