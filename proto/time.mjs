// time.mjs OUT.json PACKAGE...: the best time and the size of each public picture with these packages, in turns
import { readFileSync, writeFileSync } from "node:fs";
import { basename, join, resolve } from "node:path";
import sharp from "sharp";
import { folder, pictures } from "../bench/pictures.mjs";
const [out, ...packs] = process.argv.slice(2), engines = [], { PART = 1, PARTS = 1, EVERY = 1, WIDTHS = "360", QUALITIES = "90", MOST = 200 } = process.env;
for (const p of packs) { const m = await import(resolve(p, "node.mjs")); await m.warmUp?.(); engines.push(m.convert); }
// Photos in JPEG files never have the pixels that a lossless writer needs. So some of them come as PNG files, too.
const all = [...pictures, ...pictures.filter(p => p.group === "photos").filter((_, i) => i % 4 === 1).map(p => ({ ...p, group: "photos-png" }))];
const wanted = all.filter(p => ["photos", "photos-png", "photos-webp", "screens", "screens-webp", "drawings"].includes(p.group)).filter((_, i) => i % EVERY === 0).filter((_, i) => i % PARTS === PART - 1), rows = [];
for (const width of WIDTHS.split(",").map(Number)) for (const quality of QUALITIES.split(",").map(Number)) for (const p of wanted) {
    const file = readFileSync(join(folder, p.file)), bytes = p.group === "photos-png" ? await sharp(file).png({ compressionLevel: 6 }).toBuffer() : file, best = engines.map(() => Infinity), sizes = [], kinds = []; let error;
    try {
        for (let all = 0, still = 0; all < MOST && (all < 25 || still < 8) || still < 3; still++) for (let k = 0; k < engines.length; k++) {
            const e = (k + still) % engines.length, t = performance.now(), r = await engines[e](bytes, { format: "webp", quality, width }), ms = performance.now() - t;
            sizes[e] = r.data.length; if (still === 0 && !kinds[e]) kinds[e] = Buffer.from(r.data.subarray(12, 16)).toString() === "VP8L" ? "L" : Buffer.from(r.data).indexOf("VP8L") > 0 && Buffer.from(r.data).indexOf("VP8 ") < 0 ? "L" : "S"; all += ms / engines.length; if (ms < best[e] * .995) still = 0; best[e] = Math.min(best[e], ms);
        }
    } catch (e) { error = e.code ?? String(e); }
    rows.push({ id: p.id ?? p.file, group: p.group, width, quality, best, sizes, kinds, error });
}
writeFileSync(out, JSON.stringify({ packs: packs.map(p => basename(p)), rows }));
