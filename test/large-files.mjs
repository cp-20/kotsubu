// Files between 8 and 32 MiB. Most of their bytes are noise, either as pixels or in parts that a reader leaves out.
import { deflateSync } from "node:zlib";
import sharp from "sharp";
import { apngOf, chunk, noise, png } from "./inputs.mjs";

const MiB = 2 ** 20, some = noise(64 << 10, Infinity), [W, H] = [640, 480];
const pixels = Buffer.alloc(3 * W * H).map((_, i) => 128 + 90 * Math.sin(i / 1999) + (some[i % some.length] & 15));
const photo = () => sharp(pixels, { raw: { width: W, height: H, channels: 3 } });
const jpeg = await photo().jpeg({ quality: 85 }).toBuffer(), later = await photo().jpeg({ quality: 85, progressive: true }).toBuffer();
const webp = await photo().webp({ quality: 80 }).toBuffer(), gif = await photo().gif({ effort: 1 }).toBuffer(), avif = await photo().avif({ quality: 50, effort: 0 }).toBuffer();
const filled = n => Buffer.concat(Array(Math.ceil(n / some.length)).fill(some)).subarray(0, n);
const segments = n => Array(Math.ceil(n / 65537)).fill(Buffer.concat([Buffer.from([0xff, 0xef, 0xff, 0xff]), filled(65533)]));
// Rows of noise without any compression: 3 bytes for each pixel
const rows = size => { const w = 3000, h = Math.floor(size / (3 * w + 1)), data = filled((3 * w + 1) * h); for (let y = 0; y < h; y++) data[y * (3 * w + 1)] = 0; return { w, h, data }; };

/** For each kind: the small file, which gives the same result if there is one, and a function that makes a file of about this size */
export const kinds = {
    jpeg: [jpeg, size => Buffer.concat([jpeg.subarray(0, 2), ...segments(size - jpeg.length), jpeg.subarray(2)])],
    "progressive jpeg": [later, size => Buffer.concat([later.subarray(0, 2), ...segments(size - later.length), later.subarray(2)])],
    // All of the image data in one chunk
    png: [, size => { const { w, h, data } = rows(size - 9999), head = Buffer.alloc(13); head.writeUInt32BE(w); head.writeUInt32BE(h, 4); head[8] = 8; head[9] = 2; return Buffer.concat([Buffer.from("89504e470d0a1a0a", "hex"), chunk("IHDR", head), chunk("IDAT", deflateSync(data, { level: 0 })), chunk("IEND")]); }],
    gif: [gif, size => { const at = gif.indexOf(Buffer.from([0x2c, 0, 0, 0, 0])), part = Buffer.concat(Array(257).fill(Buffer.concat([Buffer.from([255]), filled(255)]))); return Buffer.concat([gif.subarray(0, at), Buffer.from([0x21, 0xfe]), ...Array(Math.floor((size - gif.length) / part.length)).fill(part), Buffer.alloc(1), gif.subarray(at)]); }],
    webp: [webp, size => { const n = size - webp.length - 8 & ~1, head = Buffer.alloc(8); head.write("noSe"); head.writeUInt32LE(n, 4); const file = Buffer.concat([webp, head, filled(n)]); file.writeUInt32LE(file.length - 8, 4); return file; }],
    tiff: [, size => { const { w, h, data } = rows(size), tags = [[256, w], [257, h], [258, 8], [259, 1], [262, 2], [273, 8 + 2 + 12 * 8 + 4], [277, 3], [279, 3 * w * h]], head = Buffer.alloc(8 + 2 + 12 * 8 + 4); head.write("II*\0", "latin1"); head.writeUInt32LE(8, 4); head.writeUInt16LE(8, 8); tags.forEach(([tag, value], i) => { head.writeUInt16LE(tag, 10 + 12 * i); head.writeUInt16LE(4, 12 + 12 * i); head.writeUInt32LE(1, 14 + 12 * i); head.writeUInt32LE(value, 18 + 12 * i); }); return Buffer.concat([head, data.subarray(0, 3 * w * h)]); }],
    avif: [avif, size => { const head = Buffer.alloc(8); head.writeUInt32BE(size - avif.length); head.write("free", 4); return Buffer.concat([avif, head, filled(size - avif.length - 8)]); }],
};
/** These stay at 8 MiB. */
export const small = {
    bmp: size => { const w = 2048, h = Math.ceil((size - 54) / (4 * w)), head = Buffer.alloc(54); head.write("BM"); head.writeUInt32LE(54, 10); head.writeUInt32LE(40, 14); head.writeInt32LE(w, 18); head.writeInt32LE(h, 22); head.writeUInt16LE(1, 26); head.writeUInt16LE(32, 28); return Buffer.concat([head, filled(4 * w * h)]); },
    "animated png": size => apngOf(20, 10, { frames: [1, 2].map(() => ({ x: 0, y: 0, w: 20, h: 10, rows: Buffer.alloc(810), delay: 1, unit: 10, gone: 0, blend: 0 })), chunks: [chunk("reSt", filled(size))] }),
};
/** The places of the width and the height, each with the number of its bytes and whether the first one is the highest. Larger ones than the picture has are a lie. */
export const sides = {
    jpeg: file => { const at = file.indexOf(Buffer.from([0xff, 0xc0, 0, 17])); return [[at + 7, 2, true], [at + 5, 2, true]]; },
    "progressive jpeg": file => { const at = file.indexOf(Buffer.from([0xff, 0xc2, 0, 17])); return [[at + 7, 2, true], [at + 5, 2, true]]; },
    png: () => [[16, 4, true], [20, 4, true]], gif: file => { const at = file.lastIndexOf(Buffer.from([0x2c, 0, 0, 0, 0])); return [[6, 2], [8, 2], [at + 5, 2], [at + 7, 2]]; },
    webp: () => [[26, 2], [28, 2]], tiff: () => [[18, 4], [30, 4]], avif: file => { const at = file.indexOf("ispe"); return [[at + 8, 4, true], [at + 12, 4, true]]; }, bmp: () => [[18, 4], [22, 4]],
};
export function setSide(file, [at, bytes, high], value) {
    for (let i = 0; i < bytes; i++) file[at + (high ? bytes - 1 - i : i)] = value / 256 ** i & 255;
}
export { MiB, png };
