// 32 colors in diagonal lines: our size, and our rows with zlib at each level (the length of its chains grows: 4, 8, 32, 16, 32, 128, 256, 1024, 4096)
import { createRequire } from "node:module"; import { resolve } from "node:path"; import { deflateSync, inflateSync } from "node:zlib";
const sharp = createRequire(process.cwd() + "/package.json")("sharp");
const data = png => { const parts = []; for (let at = 8; at < png.length;) { const n = png.readUInt32BE(at); if (png.toString("latin1", at + 4, at + 8) === "IDAT") parts.push(png.subarray(at + 8, at + 8 + n)); at += n + 12; } return Buffer.concat(parts); };
const packages = []; for (const p of process.argv.slice(2)) packages.push([p, (await import(resolve(p, "node.mjs"))).convert]);
for (const [w, h] of [[200, 160], [320, 240], [333, 257], [640, 480]]) {
    const d = Buffer.alloc(3 * w * h); for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) { const i = Math.floor((x / w + y / h) * 32) % 32; d.set([i, (17 * i + 39) & 255, (29 * i + 155) & 255], 3 * (y * w + x)); }
    const file = await sharp(d, { raw: { width: w, height: h, channels: 3 } }).png().toBuffer(), sizes = [];
    let rows; for (const [name, convert] of packages) { const png = Buffer.from((await convert(file, { format: "png" })).data), z = data(png); sizes.push(`${name.replace(/.*dist-/, "")} ${z.length} (kind ${png[25]}, ${png[24]} bits)`); rows = inflateSync(z); }
    const theirs = data(await sharp(file).png({ palette: true }).toBuffer());
    console.log(`${w}x${h}`, sizes.join(", "), "| sharp", theirs.length, "| our rows, zlib 1-9:", [1, 2, 3, 4, 5, 6, 7, 8, 9].map(level => deflateSync(rows, { level, memLevel: 9 }).length).join(" "));
}
