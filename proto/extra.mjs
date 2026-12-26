// node extra.mjs dist-old dist-new: the example with 32 colors, optimize() with the public screens, and noise
import { readFileSync } from "node:fs"; import { resolve } from "node:path"; import { cpus } from "node:os"; import sharp from "sharp";
const { pictures, folder } = await import(resolve("bench/pictures.mjs")), engines = [];
for (const p of process.argv.slice(2)) engines.push(await import(resolve(p, "node.mjs")));
console.log(cpus()[0].model);
const turns = async (run, least = 3, most = 40, ms = 150) => { const best = engines.map(() => Infinity), out = []; for (let n = 0, all = 0; n < least || all < ms && n < most; n++) for (const [i, e] of engines.entries()) { const t = performance.now(); out[i] = await run(e); const d = performance.now() - t; all += d / engines.length; best[i] = Math.min(best[i], d); } return { best, out }; };
const asPng = (w, h, data) => sharp(data, { raw: { width: w, height: h, channels: 4 } }).png({ compressionLevel: 1 }).toBuffer();
console.log("32 colors, diagonal lines: old, new, sharp with a palette");
for (const [w, h] of [[64, 64], [97, 61], [128, 128], [200, 160], [256, 256], [320, 240], [333, 257], [640, 480]]) {
    const data = Buffer.alloc(4 * w * h), index = Buffer.alloc(3 * w * h);
    for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) { const i = Math.floor((x / w + y / h) * 32) % 32; data.set([i, (17 * i + 39) & 255, (29 * i + 155) & 255, 255], 4 * (y * w + x)); }
    const file = await asPng(w, h, data), { out } = await turns(e => e.convert(file, { format: "png" }), 1, 1, 0);
    console.log(` ${w}x${h}`, ...out.map(r => r.data.length), (await sharp(data, { raw: { width: w, height: h, channels: 4 } }).png({ palette: true, colours: 32, compressionLevel: 9, effort: 10, dither: 0 }).toBuffer()).length);
}
console.log("optimize() of public screens at their own size: bytes of the file, old, new, ms old, new, action");
const sums = { file: 0, bytes: [0, 0], ms: [0, 0], n: 0, better: 0 }, all = [];
for (const p of pictures.filter(p => p.group === "screens")) try {
    const file = readFileSync(folder + p.file), { best, out } = await turns(e => e.optimize(file, { format: "png" }), 3, 12, 300);
    const size = out.map(r => r.data.length); all.push([p.id, file.length, ...size, ...best.map(x => +x.toFixed(1)), out[1].action]); sums.file += file.length; sums.n++; if (size[1] < size[0]) sums.better++;
    size.forEach((s, i) => sums.bytes[i] += s); best.forEach((b, i) => sums.ms[i] += b);
} catch (e) { console.log(" ", p.id, e.code ?? String(e)); }
for (const a of all) console.log(" ", ...a); console.log("sum", JSON.stringify(sums));
console.log("Worst case: noise, ns for each pixel, old and new");
let seed = 1; const random = () => (seed = Math.imul(seed, 1664525) + 1013904223 >>> 0) >>> 24;
for (const [name, fill] of [["RGBA", () => random()], ["opaque", (i) => i % 4 === 3 ? 255 : random()], ["gray", null], ["16 colors", null], ["256 colors", null], ["one bit of noise", (i) => i % 4 === 3 ? 255 : 128 + (random() & 1)], ["two bits", (i) => i % 4 === 3 ? 255 : 128 + (random() & 3)], ["repeats", null]])
    for (const [w, h] of [[63, 65], [128, 128], [129, 128], [256, 256], [1000, 1000]]) {
        const data = Buffer.alloc(4 * w * h), colors = Array.from({ length: 256 }, () => [random(), random(), random(), 255]);
        for (let i = 0; i < w * h; i++) { const v = random(); data.set(name === "gray" ? [v, v, v, 255] : name === "16 colors" ? colors[v & 15] : name === "256 colors" ? colors[v] : name === "repeats" ? [i % 7, (i * i >> 7) & 255, i >> 9 & 255, 255 - (v & 1)] : [fill(4 * i), fill(4 * i + 1), fill(4 * i + 2), fill(4 * i + 3)], 4 * i); }
        const file = await asPng(w, h, data), read = await turns(e => e.convert(file, { format: "rgba" }).catch(() => ({ data: [] })), 3, 40, 100), { best, out } = await turns(e => e.convert(file, { format: "png" }), 3, 40, 200);
        console.log(` ${name} ${w}x${h}`, ...best.map((b, i) => (1e6 * b / w / h).toFixed(0)), `(reading ${(1e6 * read.best[1] / w / h).toFixed(0)})`, `${best.map(b => b.toFixed(2)).join(" → ")} ms`, ...out.map(r => r.data.length));
    }
process.exit(0);
