// SECONDS=20 node random.mjs NAME...: random pictures, sizes and batches: the same bytes as base?
import { resolve } from "node:path";
const names = process.argv.slice(2), mods = []; for (const n of ["base", ...names]) mods.push(await (await import(resolve("../resize", n + ".mjs"))).default());
let state = +(process.env.SEED ?? 1); const some = n => { state = Math.imul(state ^ state >>> 15, 0x2c1b3c6d) + 0x9e3779b9 | 0; let t = Math.imul(state ^ state >>> 12, 0x297a2d39); return ((t ^ t >>> 15) >>> 0) % n; };
const end = performance.now() + 1000 * +(process.env.SECONDS ?? 20), wrong = {}; let count = 0;
while (performance.now() < end) {
    const tall = !some(6), w = 1 + some(tall ? 40 : some(4) ? 300 : 1200), h = 1 + some(tall ? 4000 : 200), ow = 1 + some(some(2) ? w : Math.ceil(w / (1 + some(12)))), oh = 1 + some(tall ? Math.min(h, 60) : some(2) ? h : Math.ceil(h / (1 + some(12)))), alpha = some(2), kernel = some(4) ? some(2) : 2, seed = some(2 ** 30);
    const px = new Uint32Array(w * h), kind = some(5), color = () => (some(1 << 24) | (alpha && some(3) ? some(3) ? 0 : some(256) : 255) << 24) >>> 0, palette = Array.from({ length: 1 + some(4) }, color), again = some(8);
    for (let y = 0; y < h; y++) {
        if (y && some(8) < again) { px.copyWithin(y * w, (y - 1) * w, y * w); if (!some(3)) px[y * w + some(w)] = color(); continue; }
        for (let x = 0; x < w; x++) px[y * w + x] = kind === 0 ? color() : kind === 1 ? palette[0] : kind === 2 ? palette[some(palette.length)] : kind === 3 ? palette[(x >> 4) % palette.length] : x && some(9) ? px[y * w + x - 1] : color();
    }
    const results = mods.map(m => { const a = m._malloc(4 * w * h), b = m._malloc(4 * ow * oh); m.HEAPU8.set(new Uint8Array(px.buffer), a); m.HEAPU8.fill(7, b, b + 4 * ow * oh);
        const status = m._pieces(w, h, ow, oh, alpha, kernel, seed, a, b), r = Buffer.from(m.HEAPU8.subarray(b, b + 4 * ow * oh)); m._free(a); m._free(b); return [status, r]; });
    count++;
    names.forEach((n, i) => { const [s, r] = results[i + 1]; if (s !== results[0][0] || !r.equals(results[0][1])) (wrong[n] ??= []).push(JSON.stringify({ w, h, ow, oh, alpha, kernel, seed, kind, again, at: r.findIndex((v, k) => v !== results[0][1][k]) })); });
}
console.log(count + " random pictures;", names.map(n => n + " differs in " + (wrong[n]?.length ?? 0)).join(", ")); for (const n of names) console.log((wrong[n] ?? []).slice(0, 6).join("\n")); process.exit(Object.keys(wrong).length ? 1 : 0);
