// guess.mjs OUT.json PACKAGE WIDTH: what webp-choice.c says about the pictures of choice.mjs, and how long it takes
import { readFileSync, readdirSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { resolve } from "node:path";
import make from "./guess-module.mjs";
const lab = process.env.HOME + "/kotsubu-lab", sharp = createRequire(lab + "/kotsubu/package.json")("sharp"); sharp.concurrency(1); sharp.cache(false);
const [out, pack, width] = process.argv.slice(2), { convert } = await import(resolve(pack, "node.mjs")), m = await make(), rows = [], room = m._room(8192 * 1024 * 4 * 2);
const steps = { 50: 38, 65: 30, 80: 19, 90: 9, 95: 4 };
const files = "photos,large,photos-webp,screens,screens-webp,drawings,drawings-white".split(",").flatMap(g => { const f = `${lab}/bench-pictures/${g.replace("-white", "")}`; return readdirSync(f).sort().map(id => ({ group: g, id, file: `${f}/${id}` })); });
for (const { group, id, file } of files) try {
    let perfect = Buffer.from((await convert(readFileSync(file), { format: "webp", width: +width, height: 8192, quality: 100 })).data); if (group.endsWith("-white")) perfect = await sharp(perfect).flatten({ background: "white" }).png().toBuffer();
    const { data, info: { width: w, height: h } } = await sharp(perfect).ensureAlpha().raw().toBuffer({ resolveWithObject: true }); if (w * h * 4 > 8192 * 1024 * 8) throw Error("large");
    for (let i = 0; i < data.length; i += 4) { const r = data[i]; data[i] = data[i + 2]; data[i + 2] = r; if (!data[i + 3]) data.fill(0, i, i + 3); }
    m.HEAPU8.set(data, room); const row = { group, id, width: +width, w, h, lossless: m._guess(room, w, h, 9, 0), repeats: m._guess(room, w, h, 9, 2), lossy: {} };
    for (const q in steps) row.lossy[q] = m._guess(room, w, h, steps[q], 1);
    let best = Infinity; for (let i = 0; i < 60; i++) { const t = performance.now(); for (let k = 0; k < 8; k++) m._guess(room, w, h, 9, 0); best = Math.min(best, (performance.now() - t) / 8); } row.ms = best;
    rows.push(row);
} catch (e) { console.log(id, String(e).slice(0, 80)); }
writeFileSync(out, JSON.stringify(rows)); console.log(out, rows.length);
