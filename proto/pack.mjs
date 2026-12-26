// node pack.mjs OUT WIDTH EVERY: the pixels of public pictures in this width, as BGRA with straight alpha
import { createRequire } from "node:module"; import { createWriteStream, existsSync, readFileSync, readdirSync } from "node:fs";
const lab = process.env.PICTURES ? "" : process.env.HOME + "/kotsubu-lab", folder = process.env.PICTURES ?? lab + "/bench-pictures", sharp = createRequire(process.env.PICTURES ? process.cwd() + "/package.json" : lab + "/kotsubu/package.json")("sharp");
sharp.concurrency(1); sharp.cache(false);
// The pixels that a conversion has, also of drawings, which are drawn in the asked size
const { convert } = process.env.PACKAGE ? await import(process.env.PACKAGE + "/node.mjs") : {};
const [out, width, every] = process.argv.slice(2), to = createWriteStream(out);
for (const group of ["photos", "large", "screens", "screens-webp", "drawings"].filter(g => existsSync(`${folder}/${g}`)))
    for (const [i, f] of readdirSync(`${folder}/${group}`).sort().entries()) {
        if (i % every && !process.env.ALL_THERE) continue;
        try {
            const file = `${folder}/${group}/${f}`, { data, info } = await sharp(convert ? (await convert(readFileSync(file), { format: "png", width: +width })).data : file, { limitInputPixels: false, density: 96 }).rotate().toColourspace("srgb")
                .resize({ width: +width, withoutEnlargement: true }).ensureAlpha().raw({ depth: "uchar" }).toBuffer({ resolveWithObject: true });
            for (let k = 0; k < data.length; k += 4) { const r = data[k]; data[k] = data[k + 2]; data[k + 2] = r; if (!data[k + 3]) data.writeUInt32LE(0, k); }
            const head = Buffer.alloc(128); head.writeInt32LE(info.width, 0); head.writeInt32LE(info.height, 4); head.write(`${group}/${f}`.slice(0, 110), 8);
            to.write(head); if (!to.write(data)) await new Promise(r => to.once("drain", r));
        } catch (e) { console.log(group, f, String(e).slice(0, 80)); }
    }
to.end();
