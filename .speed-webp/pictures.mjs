// Pictures at 360 px as the encoder gets them: node pictures.mjs EVERY GROUP... -> cache/GROUP-ID.{bin,json}
import { createRequire } from "node:module"; import { createHash } from "node:crypto"; import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs"; import { dirname, resolve } from "node:path";
const root = resolve(import.meta.dirname, ".."), sharp = createRequire(root + "/package.json")("sharp"); sharp.concurrency(1);
const { pictures, folder } = await import(root + "/bench/pictures.mjs"), [every, ...groups] = process.argv.slice(2), cache = import.meta.dirname + "/cache/"; mkdirSync(cache, { recursive: true });
const list = groups.flatMap(g => pictures.filter(p => p.group === g).filter((_, i) => i % +every === 0));
const file = async p => { const f = folder + p.file; if (existsSync(f)) return readFileSync(f);
    for (let n = 0; ; n++) try { const d = Buffer.from(await (await fetch(p.url)).arrayBuffer()); if (createHash("sha256").update(d).digest("hex") !== p.sha256) throw new Error("another file"); mkdirSync(dirname(f), { recursive: true }); writeFileSync(f, d); return d; } catch (e) { if (n > 5) throw new Error(p.id + ": " + e.message); await new Promise(r => setTimeout(r, 2000 * (n + 1))); } };
const clip = x => x < 0 ? 0 : x > 255 ? 255 : Math.round(x);
await Promise.all(Array.from({ length: 4 }, async () => { for (let p; (p = list.pop());) try {
    const { data, info: { width: w, height: h } } = await sharp(await file(p), { limitInputPixels: false, density: 96 }).rotate().toColourspace("srgb").resize({ width: 360, withoutEnlargement: true }).flatten({ background: "white" }).removeAlpha().raw({ depth: "uchar" }).toBuffer({ resolveWithObject: true });
    const planes = p.group === "photos" || p.group === "large", W = w + 15 & ~15, H = h + 15 & ~15; let out;
    if (planes) { // like a JPEG file, whose planes go to the encoder without a detour
        out = new Uint8Array(W * H * 1.5); const at = (x, y) => 3 * (Math.min(y, h - 1) * w + Math.min(x, w - 1));
        for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) { const i = at(x, y); out[y * W + x] = clip(16 + (65.481 * data[i] + 128.553 * data[i + 1] + 24.966 * data[i + 2]) / 255); }
        for (let y = 0; y < H / 2; y++) for (let x = 0; x < W / 2; x++) { let r = 0, g = 0, b = 0; for (let k = 0; k < 4; k++) { const i = at(2 * x + k % 2, 2 * y + (k >> 1)); r += data[i] / 4; g += data[i + 1] / 4; b += data[i + 2] / 4; }
            out[W * H + y * W / 2 + x] = clip(128 + (-37.797 * r - 74.203 * g + 112 * b) / 255); out[W * H * 1.25 + y * W / 2 + x] = clip(128 + (112 * r - 93.786 * g - 18.214 * b) / 255); }
    } else { out = new Uint8Array(4 * w * h); for (let i = 0; i < w * h; i++) { out[4 * i] = data[3 * i + 2]; out[4 * i + 1] = data[3 * i + 1]; out[4 * i + 2] = data[3 * i]; out[4 * i + 3] = 255; } }
    const name = cache + p.id.replaceAll("/", "-"); writeFileSync(name + ".bin", out); writeFileSync(name + ".json", JSON.stringify({ id: p.id, group: p.group, w, h, planes, blocks: W * H / 256 }));
} catch (e) { console.log(p.id + ": " + e.message); } }));
