// GROUP=screens-webp EVERY=1 WIDTH=360 SHARD=0/1 node bench.mjs OUT NAME...: the resizer alone, with several versions in turns
import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { resolve } from "node:path";
import sharp from "sharp";
import { pictures, folder } from "../bench/pictures.mjs";
const [out, ...names] = process.argv.slice(2), width = +(process.env.WIDTH ?? (/^icons/.test(process.env.GROUP) ? 128 : 360)), group = process.env.GROUP, every = +(process.env.EVERY ?? 1), [part, parts] = (process.env.SHARD ?? "0/1").split("/").map(Number);
const icons = /^icons-(png|webp)-(\d+)$/.exec(group); const ids = process.env.IDS?.split(","); const ms = +(process.env.MS ?? 40), all = pictures.filter(p => p.group === (icons ? "drawings" : group) && (!ids || ids.includes(p.id.split("/")[1]))).filter((_, i) => icons ? i < 30 : !(i % every) && i / every % parts === part), rows = [];
const mods = []; for (const n of names) mods.push(await (await import(resolve("../resize", n + ".mjs"))).default());
sharp.concurrency(1);
for (const p of all) {
    const planes = group.startsWith("photos") || group === "large", image = icons ? sharp(await sharp(folder + p.file).resize(+icons[2], +icons[2], { fit: "inside" }).ensureAlpha().png().toBuffer()) : sharp(folder + p.file), meta = await image.metadata();
    const { data, info } = await (planes ? image.removeAlpha() : image.ensureAlpha()).toColourspace("srgb").raw().toBuffer({ resolveWithObject: true }), { width: w, height: h } = info;
    // Both sides at most `width`, like the benchmark
    const [ow, oh] = w <= width && h <= width ? [w, h] : width * h <= width * w ? [width, Math.max(1, Math.floor(h * width / w))] : [Math.max(1, Math.floor(w * width / h)), width];
    if (ow === w) continue;
    const calls = [], sums = [];
    let alpha = 0;
    if (!planes) { for (let i = 0; i < data.length; i += 4) { const r = data[i]; data[i] = data[i + 2]; data[i + 2] = r; if (data[i + 3] !== 255) alpha = 1; } }
    // A PNG file with an alpha channel counts as translucent, also if it is opaque.
    const png = group === "screens" || icons?.[1] === "png", clear = png ? +!!meta.hasAlpha : alpha, kernel = png ? 1 : 0;
    const same = new Uint8Array(h); for (let y = 1; !planes && y < h; y++) same[y] = +(data.compare(data, y * w * 4, y * w * 4 + w * 4, (y - 1) * w * 4, y * w * 4) === 0);
    for (const m of mods) {
        const stride = w + 64 & ~15, a = m._malloc(planes ? stride * (h + 64) : data.length + 64), b = m._malloc(h), size = ow * oh * 4 + 4096 * 64, c = m._malloc(size);
        if (planes) { const v = m.HEAPU8.subarray(a, a + stride * h); for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) v[y * stride + x] = data[(y * w + x) * 3 + 1]; }
        else m.HEAPU8.set(data, a), m.HEAPU8.set(same, b);
        const os = ow + 15 & ~15, call = planes ? idle => { m._plane(w, h, ow, oh, 0, a, stride, c, os, idle); m._plane(w, h, ow, oh, 1, a, stride, c, os, idle); m._plane(w, h, ow, oh, 1, a, stride, c, os, idle); }
            : idle => { if (m._pixels(w, h, ow, oh, clear, kernel, +png, a, b, c, idle)) throw new Error("no filter"); };
        call(0); if (planes) m._plane(w, h, ow, oh, 0, a, stride, c, os, 0);
        sums.push(createHash("sha1").update(m.HEAPU8.subarray(c, c + (planes ? os * oh : ow * oh * 4))).digest("hex").slice(0, 8)); calls.push(call); call.free = () => { m._free(a); m._free(b); m._free(c); };
    }
    const best = calls.map(() => Infinity), t = calls.map(() => 0);
    for (let i = 0; i < 6 || (t[0] < ms && i < 400); i++) for (const e of i % 2 ? [...calls.keys()] : [...calls.keys()].reverse()) { globalThis.runs = (globalThis.runs ?? 0) + 1; const s = performance.now(); calls[e](0); const d = performance.now() - s; t[e] += d; best[e] = Math.min(best[e], d); }
    // Without the time that filling the small buffer takes
    let idle = Infinity; for (let i = 0; i < 12; i++) { const s = performance.now(); calls[0](1); idle = Math.min(idle, performance.now() - s); }
    for (const e of calls.keys()) best[e] -= idle;
    for (const c of calls) c.free();
    rows.push({ id: p.id, w, h, ow, oh, clear, alpha, equal: same.reduce((a, b) => a + b, 0), best, sums, right: sums.every(s => s === sums[0]) });
}
writeFileSync(out, JSON.stringify(rows));
if (parts === 1) (await import("./show.mjs")).show(names, rows, group);
process.exit(0);
