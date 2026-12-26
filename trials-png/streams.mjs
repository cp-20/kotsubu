// streams.mjs OUT: the compressed pixels of the 120 public screenshots, and of ten photos as PNG files
import { mkdirSync, readFileSync, readdirSync, writeFileSync } from "node:fs";
import sharp from "sharp";
const out = process.argv[2], root = process.env.PICTURES ?? process.env.HOME + "/kotsubu-lab/bench-pictures/";
mkdirSync(out, { recursive: true });
const pixels = png => {
    const parts = [];
    for (let at = 8; at + 12 <= png.length;) {
        const n = png.readUInt32BE(at), kind = png.toString("latin1", at + 4, at + 8);
        if (kind === "IDAT") parts.push(png.subarray(at + 8, at + 8 + n));
        at += 12 + n;
    }
    return Buffer.concat(parts);
};
for (const f of readdirSync(root + "screens").filter(f => f.endsWith(".png"))) writeFileSync(`${out}/s${f.replace(".png", ".z")}`, pixels(readFileSync(root + "screens/" + f)));
const photos = readdirSync(root + "photos").sort(), chosen = photos.filter((_, i) => i % Math.floor(photos.length / 10) === 0).slice(0, 10);
for (const f of chosen) {
    if (process.env.PART && chosen.indexOf(f) % process.env.PARTS !== process.env.PART - 1) continue;
    const png = await sharp(root + "photos/" + f).removeAlpha().toColourspace("srgb").png({ compressionLevel: 6, adaptiveFiltering: true }).toBuffer();
    writeFileSync(`${out}/p${f.replace(/\W.*/, "")}.png`, png);
    writeFileSync(`${out}/p${f.replace(/\W.*/, "")}.z`, pixels(png));
}
console.log(readdirSync(out).length, "files");
