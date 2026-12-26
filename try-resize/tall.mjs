import { resolve } from "node:path"; const mods = []; for (const n of ["base", "old-now", "now"]) mods.push(await (await import(resolve("../resize", n + ".mjs"))).default());
let s = 1; const some = n => (s = Math.imul(s, 1664525) + 1013904223 >>> 0, (s >>> 8) % n); const counts = {};
for (let i = 0; i < 300; i++) { const w = 10, h = 3454, ow = 5, oh = 22, px = new Uint32Array(w * h).map(() => some(2 ** 24) | 0xff000000), seed = some(2 ** 24);
 const r = mods.map(m => { const a = m._malloc(4 * w * h), b = m._malloc(4 * ow * oh); m.HEAPU8.set(new Uint8Array(px.buffer), a); m.HEAPU8.fill(7, b, b + 440); const st = m._pieces(w, h, ow, oh, 0, 0, seed, a, b), x = Buffer.from(m.HEAPU8.subarray(b, b + 440)).toString("hex"); m._free(a); m._free(b); return st + x; });
 const k = r[0][0] + (r[1] === r[0]) + (r[2] === r[0]); counts[k] = (counts[k] ?? 0) + 1; }
console.log(counts); process.exit(0);
