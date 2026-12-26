// node lab/prep.mjs WIDTH EVERY FROM STEP: raw pixels of public pictures as our encoder gets them, and the bytes of libwebp
import { readFileSync, writeFileSync, mkdirSync } from "node:fs"; import sharp from "sharp"; import { pictures, folder } from "../bench/pictures.mjs";
const [width, every, from, step] = process.argv.slice(2).map(Number); sharp.concurrency(1); sharp.cache(false);
const out = `raw-few/`, rows = []; mkdirSync(out, { recursive: true }); let k0 = 0;
for (const g of ["photos", "large", "screens", "drawings"]) for (const [i, p0] of pictures.filter(p => p.group === g).entries()) {
    if (!process.env.IDS.split(",").includes(p0.id)) continue;
    try {
        let p = sharp(folder + p0.file, { limitInputPixels: false, density: 96 }).rotate().toColourspace("srgb").resize({ width, withoutEnlargement: true });
        if (g !== "drawings") p = p.flatten({ background: "white" });
        const { data, info } = await p.ensureAlpha().raw({ depth: "uchar" }).toBuffer({ resolveWithObject: true });
        for (let k = 0; k < data.length; k += 4) if (!data[k + 3]) data.fill(0, k, k + 4);
        const png = await sharp(data, { raw: info }).png({ compressionLevel: 1 }).toBuffer(), colors = new Set(new Uint32Array(data.buffer, data.byteOffset, data.length / 4));
        const [m4, m6] = await Promise.all([[4, 80], [6, 100]].map(([effort, quality]) => sharp(png).webp({ lossless: true, effort, quality }).toBuffer()));
        for (let k = 0; k < data.length; k += 4) { const t = data[k]; data[k] = data[k + 2]; data[k + 2] = t; }
        const id = p0.id.replace("/", "-"); writeFileSync(out + id, data); rows.push([id, g, info.width, info.height, colors.size, m4.length, m6.length].join(" "));
    } catch (e) { console.log(p0.id, String(e).slice(0, 100)); }
}
writeFileSync(`${out}list-${from}.txt`, rows.join("\n") + (rows.length ? "\n" : ""));
