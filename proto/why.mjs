// node why.mjs PACK NAME: what is wrong with the wrong files?
import { readFileSync } from "node:fs"; import { inflateSync, inflateRawSync } from "node:zlib"; import { resolve } from "node:path";
const d = readFileSync(process.argv[2]), m = await (await import(resolve("../work", process.argv[3] + ".mjs"))).default(); let seen = 0;
for (let at = 0; at < d.length && seen < 5;) { const w = d.readInt32LE(at), h = d.readInt32LE(at + 4), id = d.toString("latin1", at + 8, d.indexOf(0, at + 8)), px = m._malloc(4 * w * h); m.HEAPU8.set(d.subarray(at + 128, at + 128 + 4 * w * h), px); at += 128 + 4 * w * h;
    const n = m._convert(px, w, h); if (m._check(px, w, h)) { m._free(px); continue; } seen++;
    const p = m._flat(), f = Buffer.from(m.HEAPU8.slice(p, p + n)); m._free(p); m._free(px); const idat = []; for (let a = 8; a < f.length;) { const k = f.readUInt32BE(a); if (f.toString("latin1", a + 4, a + 8) === "IDAT") idat.push(f.subarray(a + 8, a + 8 + k)); a += k + 12; }
    const z = Buffer.concat(idat), kind = f[25], depth = f[24], row = Math.ceil(w * depth * { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 }[kind] / 8) + 1; let what;
    try { const r = inflateSync(z); what = `inflates to ${r.length} of ${row * h}, filters ${[...new Set(Array.from({ length: h }, (_, y) => r[y * row]))]}`; } catch (e) { let r = Buffer.alloc(0); try { r = inflateRawSync(z.subarray(2)); } catch (x) {}
        let a = 1, b = 0; for (const v of r) { a = (a + v) % 65521; b = (b + a) % 65521; }
        const u = { 2: [2, 1, 0], 6: [2, 1, 0, 3], 0: [0], 4: [0, 3] }[kind], src = d.subarray(at - 4 * w * h, at); let bad = [];
        if (u) for (let y = 0; y < h && bad.length < 6; y++) if (r[y * row] === 0) for (let x = 0; x < w * u.length && bad.length < 6; x++) if (r[y * row + 1 + x] !== src[4 * (y * w + Math.floor(x / u.length)) + u[x % u.length]]) bad.push([y * row + 1 + x, r[y * row + 1 + x], src[4 * (y * w + Math.floor(x / u.length)) + u[x % u.length]]].join(":"));
        globalThis.note = " adler in the data " + (b * 65536 + a).toString(16) + ", stored " + z.readUInt32BE(z.length - 4).toString(16) + ", wrong bytes " + bad.join(" "); what = `partial ${r.length} of ${row * h}` + (globalThis.note ?? ""); }
    console.log(id, w, h, "kind", kind, depth, "row", row, what); }
