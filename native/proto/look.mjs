// node look.mjs LIST.json "NAME,NAME" QUALITY OUT GROUP/ID:X,Y,W,H...: parts of the source and of the results next to each other, 3 times as large (WIDTH=360)
import { createHash } from "node:crypto"; import { existsSync, readFileSync } from "node:fs"; import { createRequire } from "node:module"; import { resolve } from "node:path";
const sharp = createRequire(import.meta.url)("sharp"), repo = resolve(import.meta.dirname, "../.."), width = +(process.env.WIDTH ?? 360), zoom = +(process.env.ZOOM ?? 3);
const [file, names, q, out, ...parts] = process.argv.slice(2), variants = JSON.parse(readFileSync(file)).filter(v => names.split(",").includes(v.name));
const modules = {}; for (const v of variants) modules[v.module ?? "now"] ??= await (await import(repo + "/build/proto/" + (v.module ?? "now") + ".mjs")).default(); const list = JSON.parse(readFileSync(repo + "/bench/pictures.json"));
const rows = [];
for (const part of parts) {
    const [id, box] = part.split(":"), p = list.find(p => p.id === id), at = `${process.env.HOME}/kotsubu-lab/bench-pictures/${id}.${p.kind === "jpeg" ? "jpg" : p.kind}`;
    const { data, info } = await sharp(at, { limitInputPixels: false, density: 96 }).rotate().toColourspace("srgb").resize({ width, withoutEnlargement: true }).flatten({ background: "white" }).removeAlpha().raw().toBuffer({ resolveWithObject: true });
    const w = info.width, h = info.height, [x, y, cw, ch] = (box ?? `0,0,${w},${h}`).split(",").map(Number), images = [data], area = { left: x, top: y, width: Math.min(cw, w - x), height: Math.min(ch, h - y) };
    const sizes = [];
    for (const v of variants) { const m = modules[v.module ?? "now"], pixels = m._malloc(4 * w * h), to = m._malloc(8 * w * h + 4096), k = m._knobs() >> 2;
    for (let i = 0; i < w * h; i++) { for (let c = 0; c < 3; c++) m.HEAPU8[pixels + 4 * i + c] = data[info.channels * i + 2 - c]; m.HEAPU8[pixels + 4 * i + 3] = 255; }
    m.HEAPF32.fill(NaN, k, k + 80); for (const [i, n] of Object.entries(v.knobs ?? {})) m.HEAPF32[k + +i] = n; const n = m._encode(pixels, w, h, +q, to); sizes.push(n); images.push(await sharp(Buffer.from(m.HEAPU8.slice(to, to + n))).removeAlpha().raw().toBuffer()); }
    console.log(id, w, h, sizes.join(" "));
    const cells = await Promise.all(images.map(d => sharp(d, { raw: { width: w, height: h, channels: 3 } }).extract(area).resize({ width: area.width * zoom, kernel: "nearest" }).png().toBuffer()));
    rows.push({ cells, w: area.width * zoom, h: area.height * zoom });
}
const W = Math.max(...rows.map(r => r.cells.length * (r.w + 6))), H = rows.reduce((s, r) => s + r.h + 6, 0); let top = 0; const layers = [];
for (const r of rows) { r.cells.forEach((input, i) => layers.push({ input, left: i * (r.w + 6), top })); top += r.h + 6; }
await sharp({ create: { width: W, height: H, channels: 3, background: "#f0f" } }).composite(layers).png().toFile(out);
