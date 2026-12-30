// Files and pictures for loops that hardly any others reach: { NAME: { data, to, options, w, h } }. With w and h, the data are pixels. passes.mjs counts them.
import { deflateSync } from "node:zlib";
import sharp from "sharp";
import { animated, apngOf, squares, flatJpeg } from "../../test/inputs.mjs";
import { chance, many } from "./readers/sources.mjs";
import { tiffFile } from "./readers/writers/worst.mjs";
import { Bits, chunk as part, Code, normal, only, riff, writeStream } from "./readers/writers/webp.mjs";

/** Colors that all have the same place in a table with 1024 of them, see native/color-table.h. Red and blue change places there. */
function neighbors(count, factor = 0x9e3779b1) {
    const found = [];
    for (let color = 0xff000000; found.length < count; color++) if (Math.imul(color, factor) >>> 22 === 7) found.push((color & 0xff00ff00 | color >>> 16 & 255 | (color & 255) << 16) >>> 0);
    return found;
}
const pixelsOf = (w, h, color) => Buffer.from(Uint32Array.from({ length: w * h }, (_, i) => color(i)).buffer);

/** A lossless WebP picture whose pixels only differ in green. The last one comes from a place in the cache of colors that nobody has written. */
function unwrittenColor(w, h, cache = 4) {
    const bits = new Bits(), size = 280 + 2 ** cache, last = size - 1, green = new Code([[5, 1], [last, 1]]);
    for (const some of [[0x2f, 8], [w - 1, 14], [h - 1, 14], [0, 4], [0, 1], [1, 1], [cache, 4], [0, 1], ...normal(many(size, i => i === 5 || i === last ? 1 : 0)), ...only(0), ...only(0), ...only(255), ...only(0)]) bits.put(...some);
    for (let i = 0; i < w * h; i++) green.put(bits, i === w * h - 1 ? last : 5);
    return riff(part("VP8L", bits.bytes()));
}

/** A lossy WebP file with this alpha */
async function withAlpha(w, h, noise, alpha) {
    const file = await sharp(noise(4 * w * h), { raw: { width: w, height: h, channels: 4 } }).webp({ quality: 80 }).toBuffer(), parts = [];
    for (let at = 12; at < file.length;) { const size = file.readUInt32LE(at + 4), name = file.toString("latin1", at, at + 4); parts.push(part(name, name === "ALPH" ? alpha : file.subarray(at + 8, at + 8 + size))); at += 8 + size + (size & 1); }
    return riff(...parts);
}

/** Samples whose opacity is already multiplied in */
function associated(w, h, colors, samples) {
    const data = Buffer.from(many(w * h * samples, i => i * 7 & 255));
    return tiffFile(data, [[256, w], [257, h], [258, ...Array(samples).fill(8)], [259, 1], [262, colors], [273, 8], [277, samples], [278, h], [279, data.length], [338, 1]]);
}

/** Numbers with 16 bits, as they are or as differences */
function halves(w, h, predicted) {
    const rows = Buffer.from(many(2 * w * h, i => i * 5 & 63)), data = predicted ? deflateSync(rows) : rows;
    return tiffFile(data, [[256, w], [257, h], [258, 16], [259, predicted ? 8 : 1], [262, 1], [273, 8], [277, 1], [278, h], [279, data.length], ...predicted ? [[317, 3]] : [], [339, 3]]);
}

// A gray JPEG file whose blocks have one level each. There are 20 kinds of them, and each kind is as frequent as the two before it together. So the best
// code for them would have more than 16 bits. All levels are so high that none of them waits for a later scan.
function rareLevels() {
    const kinds = many(20, i => ({ place: 1 + i % 4, size: 5 + (i >> 2) })).reverse(), often = [1, 1];
    while (often.length < kinds.length) often.push(often.at(-1) + often.at(-2));
    const blocks = kinds.flatMap(({ place, size }, i) => many(often[i], () => [place, size])), side = Math.ceil(Math.sqrt(blocks.length));
    // The code of each symbol is its place in the list, with 8 bits. The end of a block is the first one.
    const symbols = [0, ...kinds.map(({ place, size }) => place - 1 << 4 | size)], code = symbol => symbols.indexOf(symbol).toString(2).padStart(8, "0");
    const bits = many(side * side, i => {
        // Mixed, and the most frequent kind for those that are left: others would no longer be as rare as they have to be.
        const [place, size] = i < blocks.length ? blocks[i * 7919 % blocks.length] : blocks.at(-1);
        return "0" + code(place - 1 << 4 | size) + "1".padEnd(size, "0") + code(0);
    }).join("");
    const segment = (marker, bytes) => [255, marker, bytes.length + 2 >> 8, bytes.length + 2 & 255, ...bytes], pixels = [8 * side >> 8, 8 * side & 255];
    return Buffer.from([255, 0xd8, ...segment(0xdb, [0, ...Array(64).fill(1)]), ...segment(0xc0, [8, ...pixels, ...pixels, 1, 1, 0x11, 0]),
        ...segment(0xc4, [0, 1, ...Array(15).fill(0), 0]), ...segment(0xc4, [16, ...many(16, i => i === 7 ? symbols.length : 0), ...symbols]), ...segment(0xda, [1, 1, 0, 0, 63, 0]),
        ...bits.match(/.{1,8}/g).flatMap(x => { const byte = parseInt(x.padEnd(8, "1"), 2); return byte === 255 ? [255, 0] : [byte]; }), 255, 0xd9]);
}

export async function rareFiles(seed = 1) {
    const { some, noise } = chance(seed), few = neighbors(24), names = {};
    // The first frame of an animation is smaller than the canvas, and the only one.
    const small = await sharp(noise(20 * 16 * 4), { raw: { width: 20, height: 16, channels: 4 } }).webp({ lossless: true }).toBuffer();
    for (const [to, width] of [["png", 0], ["webp", 20], ["jpeg", 0]]) names[`a small frame, to ${to}`] = { data: animated(20, 16, [small], 50, [40, 30], [10, 8]), to, options: { width } };
    // The frames of these go to another module, as for an AVIF file. There are no marks for what has changed, and some frames go away again.
    const frame = (x, y, w, h, gone, blend) => ({ x, y, w, h, gone, blend, delay: 1, unit: 20, rows: Buffer.concat(many(h, () => Buffer.concat([Buffer.alloc(1), noise(4 * w)]))) });
    names["frames of an APNG file"] = { data: apngOf(40, 30, { frames: [frame(0, 0, 40, 30, 0, 0), frame(4, 6, 20, 11, 1, 0), frame(3, 2, 17, 20, 2, 1), frame(8, 8, 9, 9, 0, 1), frame(0, 0, 40, 30, 1, 0), frame(1, 1, 5, 5, 0, 0)] }), to: "avif" };
    const step = await sharp(noise(24 * 18 * 4), { raw: { width: 24, height: 18, channels: 4 } }).webp({ lossless: true }).toBuffer();
    names["frames of a WebP file"] = { data: animated(24, 18, [step, step, step], 50, [40, 30], [10, 8]), to: "avif" };
    // The other way around: another module has read an animation, which has to be turned.
    for (const to of ["webp", "png"]) names[`turned frames, to ${to}`] = { frames: many(3, () => noise(4 * 40 * 30)), w: 40, h: 30, to, options: { quality: 100 } };
    // Six samples of each block, once from a picture, and once from waves that are stronger than those of any picture
    const photo = await sharp(noise(96 * 96 * 3).map(v => 100 + (v >> 3)), { raw: { width: 96, height: 96, channels: 3 } }).jpeg({ quality: 90, chromaSubsampling: "4:4:4" }).toBuffer();
    names["six samples of each block"] = { data: photo, to: "webp", options: { width: 60, effort: "fast" } };
    names["six samples of strong blocks"] = { data: squares(many(16, i => i % 2 ? 2000 : -2000), { step: 255 }), to: "jpeg", options: { width: 80, effort: "fast" } };
    for (const to of ["png", "webp"]) names[`colors with one place, to ${to}`] = { data: pixelsOf(40, 80, i => i > 200 ? few[(i * 7 + (i >> 5)) % few.length] : 0xff000000 + 0x54321 * (i % 200)), w: 40, h: 80, to, options: { quality: 100 } };
    // The rows at the top repeat, so that the search for the best way begins. Then nothing does.
    names["noise behind repeated rows"] = { data: pixelsOf(256, 1200, i => 0xff000000 + 0xff01 * (i < 256 * 400 ? (i >> 8) % 50 : some(200))), w: 256, h: 1200, to: "png", options: { effort: "small" } };
    names["alpha as it is, as the difference to the row above"] = { data: await withAlpha(40, 30, noise, Buffer.concat([Buffer.of(2 << 2), noise(40 * 30)])), to: "png", options: {} };
    // Some of these have a table with more than 16 levels.
    for (let i = 0; i < 16; i++) {
        const bits = new Bits();
        writeStream(bits, 40, 30, true);
        names[`random codes for alpha, ${i}`] = { data: await withAlpha(40, 30, noise, Buffer.concat([Buffer.of(1), bits.bytes()])), to: "png", options: {} };
    }
    names["an unwritten color of the cache"] = { data: unwrittenColor(64, 64), to: "png", options: {} };
    for (const [name, colors, samples] of [["inks", 5, 5], ["L*a*b*", 8, 4], ["L*", 8, 2]]) names[`${name} with multiplied opacity`] = { data: associated(20, 12, colors, samples), to: "png", options: {} };
    for (const predicted of [false, true]) names[`numbers with 16 bits, ${predicted ? "differences" : "as they are"}`] = { data: halves(20, 12, predicted), to: "png", options: {} };
    // Repacking keeps the symbols of all scans until each one has its code, but not of those that take too much memory.
    names["codes with more than 16 bits"] = { data: rareLevels(), to: "repacked" };
    names["many blocks"] = { data: flatJpeg(5120, 5120, {}), to: "repacked", options: { effort: "small" } };
    return names;
}
