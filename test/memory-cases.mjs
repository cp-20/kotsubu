// Conversions whose need for memory is compared with the plans in native/proofs/Rules.lean.
// memory.test.mjs does this with the finished module, and native/test/memory.mjs sees each
// request of a module with the address sanitizer.
import { deflateSync } from "node:zlib";
import { animation, convert } from "../src/engine/core.mjs";
import { nativeMovie } from "../src/engine/sequence.mjs";
import { animated, apngOf, chunk, flat, flatJpeg, fullApng, growing, noise, png, tiff } from "./inputs.mjs";
import { partSide } from "../src/engine/geometry.mjs";
import * as plans from "./memory-plans.mjs";

const { ceil, floor, max, min } = Math;
const u16 = n => [n & 255, n >> 8], u32 = n => [...u16(n & 65535), ...u16(n >>> 16)];

/* ---- Files ---- */

// A color profile without tags, but with data behind them that doesn't compress
function profileOf(size) {
    const data = Buffer.alloc(size);
    for (let i = 132, seed = 1; i < size; i++) data[i] = (seed = Math.imul(1664525, seed) + 1013904223 >>> 0) >>> 24;
    data.writeUInt32BE(size);
    data.set([4, 32], 8);
    data.write("mntrRGB XYZ ", 12);
    data.write("acsp", 36);
    return data;
}
// The largest one that is kept, and one that is too large
const profile = profileOf(256 << 10), huge = profileOf(1 << 20);

// Insert chunks behind the header of a PNG file.
function pngWith(file, ...chunks) {
    return Buffer.concat([file.subarray(0, 33), ...chunks, file.subarray(33)]);
}
const iccp = (data = profile) => chunk("iCCP", Buffer.concat([Buffer.from("x\0\0"), deflateSync(data)]));
const gray = Buffer.from(profile);
gray.write("GRAY", 16);

// Insert segments at the start of a JPEG file: a profile, or a side that is up
function jpegWith(file, ...segments) {
    return Buffer.concat([file.subarray(0, 2), ...segments.map(([marker, data]) =>
        Buffer.concat([Buffer.from([255, marker, data.length + 2 >> 8, data.length + 2 & 255]), data])), file.subarray(2)]);
}
const profileSegments = Array.from({ length: 5 }, (_, i) => [0xe2,
    Buffer.concat([Buffer.from("ICC_PROFILE\0"), Buffer.from([i + 1, 5]), profile.subarray(i * 60000, (i + 1) * 60000)])]);
const turned = [0xe1, Buffer.from([...Buffer.from("Exif\0\0II"), 42, 0, 8, 0, 0, 0, 1, 0, 0x12, 1, 3, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0])];

// Insert the profile into a WebP file. A simple file gets the header which it needs then.
function webpWith(file, w, h) {
    const u24 = n => [n, n >> 8, n >> 16], part = (name, data) => Buffer.concat([Buffer.from(name), Buffer.from(u32(data.length)), data]);
    const simple = file.toString("latin1", 12, 16) !== "VP8X", rest = file.subarray(simple ? 12 : 30);
    const head = simple ? part("VP8X", Buffer.from([0, 0, 0, 0, ...u24(w - 1), ...u24(h - 1)])) : Buffer.from(file.subarray(12, 30));
    head[8] |= 32;
    return part("RIFF", Buffer.concat([Buffer.from("WEBP"), head, part("ICCP", profile), rest]));
}

// An animated WebP file with a million empty chunks that nobody knows
function chunksWebp(w, h) {
    const file = flat.animated(w, h, 3), junk = Buffer.alloc(4e6, "junk\0\0\0\0"), start = 44;
    const all = Buffer.concat([file.subarray(0, start), junk, file.subarray(start), junk]);
    all.writeUInt32LE(all.length - 8, 4);
    return all;
}

// The bytes of all rows with their filters, in a PNG file with so many bits for each pixel
function rowBytes(w, h, bits, interlaced) {
    const passes = interlaced ? [[0, 0, 8, 8], [4, 0, 8, 8], [0, 4, 4, 8], [2, 0, 4, 4], [0, 2, 2, 4], [1, 0, 2, 2], [0, 1, 1, 2]] : [[0, 0, 1, 1]];
    return passes.reduce((sum, [x, y, dx, dy]) => {
        const across = ceil((w - x) / dx), down = ceil((h - y) / dy);
        return sum + (across > 0 && down > 0 ? (ceil(bits * across / 8) + 1) * down : 0);
    }, 0);
}

// Samples with 16 bits and a gamma value need the largest table.
const rare = { depth: 16, chunks: [chunk("gAMA", Buffer.from([0, 1, 134, 160]))] };
function deepPng(w, h, interlaced) {
    const big = n => [n >>> 24, n >> 16 & 255, n >> 8 & 255, n & 255];
    return Buffer.concat([Buffer.from("89504e470d0a1a0a", "hex"),
        chunk("IHDR", Buffer.from([...big(w), ...big(h), rare.depth, 6, 0, 0, interlaced ? 1 : 0])), ...rare.chunks,
        chunk("IDAT", deflateSync(Buffer.alloc(rowBytes(w, h, 64, interlaced)), { level: 1 })), chunk("IEND")]);
}

// A bitmap whose rows are runs of the same color
function bmp(w, h) {
    const row = [];
    for (let left = w; left; left -= min(left, 255)) row.push(min(left, 255), 1);
    const data = Buffer.concat([...Array(h).fill(Buffer.from([...row, 0, 0])), Buffer.from([0, 1])]);
    return Buffer.concat([Buffer.from("BM"), Buffer.from([...u32(62 + data.length), 0, 0, 0, 0, ...u32(62), ...u32(40), ...u32(w), ...u32(h),
        1, 0, 8, 0, 1, 0, 0, 0, ...u32(data.length), ...Array(8).fill(0), 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 99, 200, 0]), data]);
}

// An animated PNG file whose frames cover the picture and go away again. The still picture
// can be another one.
function pngMovie(w, h, count, { poster, ...more } = {}) {
    const channels = [1, 0, 3, 1, 2, 0, 4][more.type ?? 6], rows = Buffer.alloc(rowBytes(w, h, (more.depth ?? 8) * channels, more.interlaced));
    return apngOf(w, h, { ...more, poster: poster && rows, frames: Array(count).fill({ x: 0, y: 0, w, h, rows, delay: 1, unit: 100, gone: 2, blend: 0 }) });
}

// A lossless WebP file with a number of groups of codes, whose picture only uses the last one.
// The places of the codes are in a picture with a pixel for each `block` pixels.
function groups(w, h, count, bits) {
    const bytes = [];
    let word = 0, used = 0;
    function put(value, width) {
        for (let i = 0; i < width; i++) {
            word |= (value >> i & 1) << used++;
            if (used === 8) bytes.push(word), word = used = 0;
        }
    }
    // A code with one symbol, or with two
    const one = symbol => (put(5, 3), put(symbol, 8)), two = (a, b) => (put(7, 3), put(a, 8), put(b, 8));
    for (const [value, width] of [[0x2f, 8], [w - 1, 14], [h - 1, 14], [0, 1 + 3], [0, 1], [1, 1], [11, 4], [1, 1], [bits - 2, 3], [0, 1]])
        put(value, width);
    // The number of a group is in green and red. A code with a single symbol has no bits.
    const last = count - 1, digits = [last & 255, last >> 8], blocks = ceil(w / 2 ** bits) * ceil(h / 2 ** bits);
    for (const x of digits) x ? two(0, x) : one(0);
    for (let i = 0; i < 3; i++) one(0);
    for (let i = 0; i < blocks; i++) for (const x of digits) if (x) put(1, 1);
    for (let i = 0; i < 5 * count; i++) one(i % 5 < 4 ? 77 : 0);
    if (used) bytes.push(word);
    if (bytes.length & 1) bytes.push(0);
    return Buffer.concat([Buffer.from("RIFF"), Buffer.from(u32(12 + bytes.length)), Buffer.from("WEBPVP8L"), Buffer.from(u32(bytes.length)), Buffer.from(bytes)]);
}

// TIFF files with one strip, or with one tile that covers the picture
const strip = (w, h, compression, data, more) =>
    tiff({ 256: w, 257: h, 258: 8, 259: compression, 262: 2, 273: 8, 277: 4, 278: h, 279: data.length, ...more }, data);
const tiles = (w, h) => [ceil(w / 16) * 16, ceil(h / 16) * 16], tileBytes = (w, h) => tiles(w, h).reduce((a, b) => 8 * a * b);
function tile(w, h, compression, data, more) {
    const [across, down] = tiles(w, h);
    return tiff({ 256: w, 257: h, 258: 16, 259: compression, 262: 2, 277: 4, 322: across, 323: down, 324: 8, 325: data.length, ...more }, data);
}
// Insert tags behind the others of a TIFF file, which has no more data there. All of them
// have the same numbers with 4 bytes each, or just bytes.
function tiffWith(file, tags, size, data) {
    const start = file.readUInt32LE(4), end = file.length - 4, at = file.length + 12 * tags.length, count = data.length / size;
    file.writeUInt16LE(file.readUInt16LE(start) + tags.length, start);
    return Buffer.concat([file.subarray(0, end), ...tags.map(tag => Buffer.from([...u16(tag), size === 4 ? 4 : 7, 0, ...u32(count), ...u32(at)])),
        Buffer.alloc(4), data]);
}
// LZW data for zeros, whose strings get longer with each code until the table is full
function lzwZeros(size) {
    const bytes = [];
    let word = 0, used = 0, left = size, next = 0, width = 9;
    function put(code) {
        word = word << width | code;
        for (used += width; used >= 8; used -= 8) bytes.push(word >> used - 8 & 255);
        word &= (1 << used) - 1;
    }
    while (left > 0) {
        if (!next || next > 4093) put(256), next = 257, width = 9;
        // This code has next - 256 zeros, or as many as are left.
        const count = min(left, next - 256);
        put(count === 1 ? 0 : 256 + count);
        left -= count;
        if (++next + 1 >> width) width++;
    }
    put(257);
    if (used) bytes.push(word << 8 - used & 255);
    return Buffer.from(bytes);
}

const tiffs = {
    // Four samples with floating point, together or with a strip for each of them
    tiffLzw: (w, h) => strip(w, h, 5, lzwZeros(16 * w * h), { 258: 32, 339: 3 }),
    tiffPlanes(w, h) {
        const data = lzwZeros(4 * w * h), at = [0, 1, 2, 3].map(i => 8 + i * data.length);
        return strip(w, h, 5, Buffer.concat(Array(4).fill(data)), { 258: 32, 273: at, 279: at.map(() => data.length), 284: 2, 339: 3 });
    },
    // All JPEG tiles are the same.
    tiffPart(w, h) {
        const data = flat.jpeg(512, 512), count = ceil(w / 512) * ceil(h / 512);
        return tiff({ 256: w, 257: h, 258: 8, 259: 7, 262: 6, 277: 3, 322: 512, 323: 512,
            ...count > 1 ? { 324: Array(count).fill(8), 325: Array(count).fill(data.length) } : { 324: 8, 325: data.length } }, data);
    },
    tiffPixar: (w, h) => strip(w, h, 32909, deflateSync(Buffer.alloc(8 * w * h), { level: 1 }), { 258: 16 }),
    tiffTile: (w, h) => tile(w, h, 8, deflateSync(Buffer.alloc(tileBytes(w, h)), { level: 1 })),
    // Nobody knows 4000 of its tags, whose values are all the same megabyte.
    tiffTags: (w, h) => tiffWith(tiffs.tiffTile(w, h), Array.from({ length: 4000 }, (_, i) => 40000 + i), 4, Buffer.alloc(1 << 20)),
    tiffRgb: (w, h) => strip(w, h, 7, flatJpeg(w, h, { progressive: true, sampling: Array(3).fill([1, 1]) }), { 277: 3 }),
    // The first way to store JPEG data, with its tables in another place than the strip
    tiffOld(w, h) {
        const file = flat.jpeg(w, h), scan = file.indexOf(Buffer.from([255, 0xda])), start = scan + 2 + file.readUInt16BE(scan + 2);
        return strip(w, h, 6, file, { 262: 6, 273: 8 + start, 277: 3, 279: file.length - start, 513: 8, 514: start });
    },
    // The second one, with a tile that has only the scan. It becomes a file of its own if it is wider than the picture.
    tiffOldTile(w, h) {
        const file = flat.jpeg(...tiles(w, h)), after = (marker, from = 0) => file.indexOf(Buffer.from([255, marker]), from) + 5;
        const dc = after(0xc4), scan = after(0xda) - 5, start = scan + 2 + file.readUInt16BE(scan + 2), three = at => Array(3).fill(8 + at);
        return tile(w, h, 6, file, { 258: 8, 262: 6, 277: 3, 324: 8 + start, 325: file.length - start, 512: 1, 519: three(after(0xdb)), 520: three(dc), 521: three(after(0xc4, dc)) });
    },
    tiffLuv(w, h) {
        const row = [];
        for (let left = w; left; left -= min(left, 127)) row.push(...left > 1 ? [min(left, 127) + 126, 0] : [1, 0]);
        return strip(w, h, 34676, Buffer.concat(Array(4 * h).fill(Buffer.from(row))), { 258: 16, 262: 32845, 277: 3 });
    },
};

// Files full of noise, with up to 8 MiB. The reader has a copy of their data because the bits of
// each byte are in the other order.
const other = Array.from({ length: 256 }, (_, i) => parseInt(i.toString(2).padStart(8, "0").split("").reverse().join(""), 2));
const reversed = (size, most) => deflateSync(noise(size, most)).map(x => other[x]), order = { 266: 2 };
const fullTiffs = {
    fullStrip: (w, h) => strip(w, h, 8, reversed(4 * w * h), order),
    fullTile: (w, h) => tile(w, h, 8, reversed(tileBytes(w, h)), order),
    fullPixar: (w, h) => tile(w, h, 32909, reversed(tileBytes(w, h)), order),
    // Each strip needs a larger copy than the one before.
    growingStrips(w, h) {
        const rows = 16, strips = Array.from({ length: ceil(h / rows) }, (_, i) => reversed(4 * w * min(rows, h - rows * i), 1024 * i));
        let at = 8;
        return strip(w, h, 8, Buffer.concat(strips), { ...order, 273: strips.map(data => (at += data.length) - data.length), 278: rows, 279: strips.map(data => data.length) });
    },
};

/* ---- Kinds ---- */

const page = (w, h) => [w, h];
// The plans for the decoders of TIFF files in their order, and the bytes of a pixel in the file. The
// rows go to the resizer, or all pixels are there at once.
const tiffRows = (decoder, depth) => (n, w, h, ...sizes) => plans.readTiffRows(n, w, h, ...sizes, w, h, depth)[decoder];
const tiffWhole = (decoder, depth, piece = page) => (n, w, h, ...sizes) => plans.readTiffWhole(n, w, h, ...sizes, ...piece(w, h), depth)[decoder];
// How to make a file, and the plan for reading it. Pictures of one color are in very small
// files, but their readers still need all of the memory that depends on the size. There is a
// file with a color profile for each reader that keeps it.
const stills = {
    png: [flat.png, plans.readPng],
    gray: [flat.gray, plans.readPng],
    noise: [(w, h) => png(w, h, true), plans.readPng],
    profilePng: [(w, h) => pngWith(png(w, h, true), iccp()), plans.readPng],
    interlaced: [flat.interlaced, plans.readInterlacedPng],
    profileInterlaced: [(w, h) => pngWith(flat.interlaced(w, h), iccp()), plans.readInterlacedPng],
    hugePng: [(w, h) => pngWith(flat.png(w, h), iccp(huge)), plans.readPng],
    hugeInterlaced: [(w, h) => pngWith(flat.interlaced(w, h), iccp(huge)), plans.readInterlacedPng],
    deep: [deepPng, plans.readPng],
    deepInterlaced: [(w, h) => deepPng(w, h, true), plans.readInterlacedPng],
    jpeg: [flat.jpeg, plans.readJpeg],
    progressive: [flat.progressive, plans.readJpeg],
    turnedJpeg: [(w, h) => jpegWith(flat.progressive(w, h), turned), plans.readJpeg],
    profileJpeg: [(w, h) => jpegWith(flat.jpeg(w, h), ...profileSegments), plans.readJpeg],
    // Samples with 16 bits. One of them has as many rows for each component as possible.
    deepRows: [(w, h) => flatJpeg(w, h, { bits: 12, sampling: [[1, 4], [1, 2], [1, 2], [1, 2]] }), plans.readJpeg],
    losslessJpeg: [(w, h) => flatJpeg(w, h, { lossless: true, bits: 16, sampling: [[1, 1]] }), plans.readJpeg],
    losslessScans: [(w, h) => flatJpeg(w, h, { lossless: true, alone: true, bits: 16, sampling: Array(4).fill([1, 1]) }), plans.readJpeg],
    deepJpeg: [(w, h) => flatJpeg(w, h, { progressive: true, bits: 12, sampling: Array(4).fill([1, 1]) }), plans.readJpeg],
    // Too many scans to keep them
    scans: [flat.scans, plans.readRareJpeg],
    manyScans: [(w, h) => flatJpeg(w, h, { progressive: true, some: 1, sampling: Array(4).fill([1, 1]) }), plans.readRareJpeg],
    rare: [flat.rare, plans.readRareJpeg],
    profileRare: [(w, h) => jpegWith(flat.rare(w, h), ...profileSegments), plans.readRareJpeg],
    webp: [flat.webp, plans.readWebp],
    profileWebp: [(w, h) => webpWith(flat.webp(w, h), w, h), plans.readWebp],
    groups: [(w, h) => groups(w, h, 256, 4), plans.readWebp],
    manyGroups: [(w, h) => groups(w, h, min(60000, floor(w * h / 4)), 2), plans.readWebp],
    single: [(w, h) => flat.animated(w, h, 1), plans.readWebp],
    gif: [flat.gif, plans.readGif],
    bmp: [bmp, plans.readBmp],
    // The reader finds out itself that the only frame is the still picture.
    onePng: [(w, h) => pngMovie(w, h, 1, { interlaced: 1 }), plans.readInterlacedPng],
    posterPng: [(w, h) => pngMovie(w, h, 1, { poster: true }), plans.readApng],
    tiff: [flat.tiff, tiffRows(0, 1)],
    tiffPixar: [tiffs.tiffPixar, tiffRows(0, 8)],
    tiffFax: [flat.tiffFax, tiffWhole(1, 1)],
    tiffLzw: [tiffs.tiffLzw, tiffRows(1, 16)],
    tiffPlanes: [tiffs.tiffPlanes, tiffWhole(0, 16)],
    tiffWebp: [flat.tiffWebp, tiffRows(4, 3)],
    tiffTile: [tiffs.tiffTile, tiffWhole(1, 8, tiles)],
    tiffTags: [tiffs.tiffTags, tiffWhole(1, 8, tiles)],
    tiffProfile: [(w, h) => tiffWith(flat.tiff(w, h), [34675], 1, profile), tiffRows(0, 1)],
    tiffProfileTile: [(w, h) => tiffWith(tiffs.tiffTile(w, h), [34675], 1, profile), tiffWhole(1, 8, tiles)],
    // One of them becomes a JPEG file, one has small tiles, and the others are read by rows.
    tiffBaseline: [(w, h) => strip(w, h, 7, flat.jpeg(w, h), { 262: 6, 277: 3 }), plans.readTiffJpeg],
    tiffPart: [tiffs.tiffPart, (n, w, h, ...sizes) => plans.readTiffWhole(n, w, h, ...sizes, 512, 512, 3)[3]],
    tiffRgb: [tiffs.tiffRgb, tiffRows(3, 3)],
    tiffJpeg: [flat.tiffJpeg, tiffWhole(4, 4)],
    tiffOld: [tiffs.tiffOld, plans.readTiffJpeg],
    tiffOldTile: [tiffs.tiffOldTile, (n, w, ...sizes) => (w % 16 ? tiffWhole(4, 3, tiles) : plans.readTiffJpeg)(n, w, ...sizes)],
    tiffLuv: [tiffs.tiffLuv, tiffRows(0, 3)],
    fullStrip: [fullTiffs.fullStrip, tiffRows(0, 4)],
    growingStrips: [fullTiffs.growingStrips, tiffRows(0, 4)],
    fullTile: [fullTiffs.fullTile, tiffWhole(1, 8, tiles)],
    fullPixar: [fullTiffs.fullPixar, tiffWhole(1, 8, tiles)],
    pixels: [(w, h) => Buffer.alloc(4 * w * h, 200), (n, ...sizes) => plans.readPixels(...sizes)],
};
// Frames for AVIF files go to another module.
const writers = (movie, pictures) => ({ webp: movie, png: movie, avif: pictures });
const gifs = writers(plans.gifMovie, plans.gifPictures), webps = writers(plans.webpMovie, plans.webpPictures);
const pngs = writers(plans.apngMovie, plans.apngPictures);
// The same GIF file with a table of 256 different colors, so its frames are only read as pixels at a high quality.
function colorful(file) {
    const table = Buffer.from(Array.from({ length: 256 }, (_, i) => [i, 255 - i, 128]).flat()), end = 13 + (6 << (file[10] & 7));
    file.copy(table, 0, 13, end);
    return Buffer.concat([file.subarray(0, 10), Buffer.from([file[10] | 7]), file.subarray(11, 13), table, file.subarray(end)]);
}
const movies = {
    slides: [(w, h) => flat.movie(w, h, 3), gifs],
    colorfulSlides: [(w, h) => colorful(flat.movie(w, h, 3)), gifs],
    restored: [(w, h) => flat.movie(w, h, 3, 3), gifs],
    growing: [(w, h) => growing(w, h, 6), gifs],
    frames: [(w, h) => flat.animated(w, h, 3), webps],
    chunks: [chunksWebp, webps],
    profileFrames: [(w, h) => webpWith(flat.animated(w, h, 3), w, h), webps],
    pngMovie: [(w, h) => pngMovie(w, h, 3), pngs],
    profileMovie: [(w, h) => pngMovie(w, h, 3, { type: 2, chunks: [iccp()] }), pngs],
    // The reader of still pictures comes to the profile before it knows that there are frames.
    earlyProfile: [(w, h) => pngWith(pngMovie(w, h, 3, { type: 2 }), iccp()), pngs],
    // A gray profile applies to every frame even though it can't stay in the result.
    grayMovie: [(w, h) => pngMovie(w, h, 3, { type: 4, chunks: [iccp(gray), ...rare.chunks] }), pngs],
    deepMovie: [(w, h) => pngMovie(w, h, 2, rare), pngs],
    hugeMovie: [(w, h) => pngMovie(w, h, 2, { ...rare, chunks: [iccp(huge), ...rare.chunks] }), pngs],
    // There is a copy of the data for each frame.
    fullMovie: [(w, h) => fullApng(w, h, { full: 1, type: 6 }), pngs],
    fullDeepMovie: [(w, h) => fullApng(w, h, { full: 1, depth: 16, chunks: [iccp(), ...rare.chunks] }), pngs],
    pixelMovie: [(w, h) => Buffer.alloc(4 * w * h, 200), writers((n, ...sizes) => plans.pixelMovie(...sizes))],
};

// The kinds so far, whose files can have any size
export const anySize = [stills, movies].flatMap(Object.keys);

// Files with noise come from the module itself. Each one needs a new instance.
export async function addNoise(create, cases = [...large, ...exact, ["grain", 320, 240], ["lossy", 320, 240]]) {
    const files = {}, make = async (w, h, options) => Buffer.from(run(await create(), "noise", png(w, h, true), w, h, options).data);
    const kinds = { grain: { format: "jpeg" }, lossy: { quality: 80 }, lossless: { quality: 100 }, storm: { quality: 100 }, fullWebp: { quality: 100 }, fullWebpTile: { quality: 100 } };
    for (const [kind, w, h] of cases)
        if (kinds[kind]) files[[kind, w, h]] ??= await make(...kind === "fullWebpTile" ? tiles(w, h) : [w, h], kinds[kind]);
    stills.grain = [(w, h) => files[["grain", w, h]], plans.readJpeg];
    stills.lossy = [(w, h) => files[["lossy", w, h]], plans.readWebp];
    stills.lossless = [(w, h) => files[["lossless", w, h]], plans.readWebp];
    stills.fullWebp = [(w, h) => strip(w, h, 50001, files[["fullWebp", w, h]]), tiffRows(4, 4)];
    stills.fullWebpTile = [(w, h) => tile(w, h, 50001, files[["fullWebpTile", w, h]], { 258: 8 }), tiffWhole(5, 4, tiles)];
    movies.storm = [(w, h) => animated(w, h, Array(3).fill(files[["storm", w, h]])), webps];
    return [Object.keys(stills), Object.keys(movies)];
}

export const source = (kind, w, h) => (stills[kind] ?? movies[kind])[0](w, h);

/* ---- Conversions ---- */

// In place of the module that writes AVIF files, which has a memory of its own
const nowhere = {
    HEAPU32: new Uint32Array(4),
    _moving_start(w, h) {
        // A profile also has room.
        this.HEAPU8 = new Uint8Array(4 * w * h + (1 << 18));
        return 1;
    },
    _moving_pixels: () => 0,
    _moving_colors: () => 0,
    _moving_add: () => 1,
    _moving_finish: () => 8,
    _moving_free() {},
};

// Convert a file with an instance of the common module. Like for convert(), `position` is the middle if it's missing.
export function run(v, kind, file, w, h, { fit, position: { x = 0.5, y = 0.5 } = {}, ...options }) {
    const p = { width: 0, height: 0, format: "webp", quality: 90, ...fit && { place: [x, y].map(n => Math.round(65536 * n)) }, ...options };
    if (kind === "pixels") return convert(v, file, "rgba", p, { width: w, height: h });
    if (kind === "pixelMovie")
        return animation(v, { width: w, height: h, frames: 3, loops: 0, next: () => ({ data: file.map(x => x += 9), ms: 50 }) }, p);
    const type = { 0x89: "png", 0xff: "jpeg", 0x47: "gif" }[file[0]] ?? "other", result = convert(v, file, type, p);
    return result.status === 409 && p.format === "avif" ? nativeMovie(v, file, type, p, nowhere) : result;
}

// The plans for this conversion: for an animation, or for reading and for writing a still
export function plansFor(kind, n, w, h, options, { width, height, data, kind: found }) {
    // Only the result says which format "auto" and "simple" have taken.
    const { quality = 90 } = options, format = ["auto", "simple"].includes(options.format) ? found : options.format ?? "webp";
    // They are about the picture before it is turned.
    const upright = (a, b) => kind === "turnedJpeg" ? [b, a] : [a, b], result = upright(width, height), [x, y] = upright(options.width, options.height);
    const sizes = [w, h, ...options.fit ? [partSide(w, h, x, y), partSide(h, w, y, x)] : [w, h], ...result];
    if (movies[kind]) return [movies[kind][1][format](n, ...sizes)];
    return [stills[kind][1](n, ...sizes), format === "webp" ? plans.writeWebp(width, height, data.length)
        : format === "png" ? plans.writePng(width, height, data.length)
        : format === "rgba" || format === "avif" ? plans.writePixels(width, height)
        : plans.writeJpeg(width, height, data.length)];
}

/* ---- Cases ---- */

// These are close to the limits, or have extreme proportions.
export const large = [
    ["png", 8192, 1464, { width: 5700 }, { width: 5700, format: "auto" }, { width: 5700, format: "simple" }, { width: 5700, format: "png" }, { width: 5000, format: "jpeg", quality: 80 }, { width: 1, height: 1 },
        { width: 8191, height: 700, fit: "cover" }, { width: 2, height: 1463, fit: "cover" }, { width: 512, height: 512, fit: "cover", format: "png" }],
    ["png", 4096, 4096, { width: 1024 }, { width: 1024, height: 600, fit: "cover", position: { y: 1 } }],
    ["noise", 1440, 1440, { format: "auto" }, { format: "simple" }, { quality: 100 }, { format: "png" }, { format: "jpeg", quality: 100 }, { format: "jpeg", quality: 60 }, {}],
    ["noise", 8192, 200, { width: 8191 }, { height: 1 }],
    ["noise", 200, 8192, { height: 8191, format: "png" }, { width: 1, quality: 100 }],
    ["profilePng", 1300, 1300, { width: 1299, format: "png" }],
    ["interlaced", 3464, 3464, { width: 2400 }, { width: 1540, format: "auto" }, { width: 2400, format: "auto" }, { width: 100, quality: 100 }, { width: 3463, height: 1700, fit: "cover" }, { width: 400, height: 300, fit: "cover" }],
    ["profileInterlaced", 3464, 3464, { width: 2400 }, { width: 2400, format: "simple" }],
    ["hugeInterlaced", 3464, 3464, { width: 2400 }],
    ["deep", 3464, 3464, { width: 2400 }],
    ["deepInterlaced", 8192, 1464, { width: 5700, format: "png" }, { height: 1 }],
    ["jpeg", 8192, 6400, { width: 2700 }, { width: 2700, format: "auto" }, { width: 2700, format: "simple" }, { width: 2700, format: "jpeg" }, { width: 360, height: 480 }, { width: 8191, height: 730, fit: "cover" }, { width: 900, height: 6399, fit: "cover", format: "jpeg" }, { width: 1, height: 6400, fit: "cover" }],
    ["progressive", 6400, 8192, { width: 2100 }, { width: 2100, format: "png" }, { width: 1300, quality: 100 }],
    ["turnedJpeg", 8192, 1464, { width: 1000 }, { width: 700, height: 8191, fit: "cover", position: { x: 0 } }],
    ["grain", 1000, 1000, {}, { quality: 100 }, { format: "png" }],
    ["deepRows", 8192, 6400, { width: 2700 }],
    ["deepRows", 8192, 732, { width: 8191 }],
    ["losslessJpeg", 8192, 6400, { width: 2700 }, { width: 8191, height: 730, fit: "cover" }],
    ["losslessScans", 4096, 4000, { width: 2400 }],
    ["losslessScans", 8192, 256, { width: 8191 }],
    ["deepJpeg", 8192, 6400, { width: 2700 }],
    ["rare", 1448, 1448, { width: 1440 }, { width: 1447, height: 9, fit: "cover" }, { format: "jpeg" }, { width: 1448 }],
    ["scans", 8192, 256, { width: 8191 }, { format: "jpeg" }],
    ["manyScans", 1448, 1448, { width: 1447 }],
    ["profileRare", 1448, 1448, { width: 1440 }],
    ["webp", 3464, 3464, { width: 2400 }, { width: 2400, format: "auto" }, { width: 2400, format: "jpeg" }, { width: 3463, height: 1700, fit: "cover" }],
    ["manyGroups", 2000, 2000, { width: 1999 }],
    ["lossy", 1300, 1300, { width: 1299 }, { width: 1299, height: 77, fit: "cover" }],
    ["single", 3000, 2000, { width: 2999, format: "png" }],
    ["gif", 8192, 1464, { width: 5700 }, { width: 8191, height: 700, fit: "cover" }],
    ["gif", 1024, 1024, { width: 1023, format: "png" }],
    ["bmp", 2048, 2048, { width: 2047 }, { width: 2047, height: 2046, fit: "cover" }, { format: "jpeg" }],
    ["onePng", 3464, 3464, { width: 2400 }],
    ["posterPng", 1448, 1448, { width: 1447 }, { width: 1447, height: 1446, fit: "cover" }],
    ["tiff", 1448, 1448, { width: 1447 }, { width: 1447, height: 1446, fit: "cover" }],
    ["tiffPixar", 1448, 1448, { width: 1447 }],
    ["tiffFax", 1448, 1448, { width: 1447 }],
    ["tiffLzw", 1448, 1448, { width: 1447 }],
    ["tiffPlanes", 1448, 1448, { width: 1447 }],
    ["tiffBaseline", 1448, 1448, { width: 1447 }, { width: 1447, format: "png" }],
    ["tiffPart", 1448, 1448, { width: 1447 }],
    ["tiffWebp", 8192, 256, { width: 8191 }, { width: 128, format: "png" }],
    ["tiffTile", 1440, 1440, { width: 1439 }, { width: 1439, height: 1438, fit: "cover" }],
    ["tiffTags", 1440, 1440, { width: 1439 }],
    ["tiffProfile", 1448, 1448, { width: 1447 }],
    ["tiffProfileTile", 1440, 1440, { width: 1439 }],
    ["tiffJpeg", 1448, 1448, { width: 1447 }, { width: 1447, height: 1446, fit: "cover" }, { width: 1447, format: "jpeg" }],
    ["tiffRgb", 1448, 1448, { width: 1447 }],
    ["tiffOld", 1448, 1448, { width: 1447 }],
    ["tiffOldTile", 1447, 1447, { width: 1446 }],
    ["tiffLuv", 1448, 1448, { width: 1447 }],
    ["fullStrip", 1448, 1448, { width: 1447 }],
    ["growingStrips", 1448, 1448, { width: 1447 }],
    ["fullTile", 1440, 1440, { width: 1439 }],
    ["fullPixar", 1440, 1440, { width: 1439 }],
    ["fullWebp", 1440, 1440, { width: 1439 }],
    ["fullWebpTile", 1440, 1440, { width: 1439 }],
    ["pixels", 2048, 2048, { width: 2047 }, { width: 2047, height: 2046, fit: "cover" }, { width: 1500, format: "auto" }, { width: 2047, format: "simple" }, { format: "rgba" }],
    ["slides", 1448, 1448, {}, { width: 1447, height: 1446, fit: "cover" }, { width: 1448, height: 1440, fit: "cover", format: "avif" }, { width: 1447, quality: 100 }, { width: 700, format: "png" }, { width: 700, format: "avif" }],
    ["restored", 1448, 1448, { quality: 100 }, { width: 1447, format: "png" }, { width: 1447, format: "avif" }],
    ["growing", 1448, 1448, {}, { width: 1447, quality: 100 }],
    ["frames", 1448, 1448, {}, { width: 1447, height: 1446, fit: "cover" }, { width: 1448, height: 1440, fit: "cover", format: "avif" }, { width: 1447 }, { width: 700, format: "png" }, { width: 1447, format: "png" }, { width: 1447, format: "avif" }],
    ["chunks", 1448, 1448, { width: 1447, quality: 100 }],
    ["profileFrames", 1448, 1448, { width: 1447, quality: 100 }, { width: 1447, format: "png" }],
    ["storm", 800, 800, {}, { width: 799 }, { quality: 100 }],
    ["pngMovie", 1448, 1448, { width: 1447 }, { width: 1447, height: 1446, fit: "cover" }, { width: 1448, height: 1440, fit: "cover", format: "avif" }, { quality: 100 }, { width: 1447, format: "png" }, { width: 1447, format: "avif" }],
    ["deepMovie", 1448, 1448, { width: 1447, quality: 100 }, { width: 1447, format: "avif" }],
    ["hugeMovie", 1448, 1448, { width: 1447, quality: 100 }],
    ["profileMovie", 1448, 1448, { width: 1447, quality: 100 }, { width: 1447, format: "png" }],
    ["grayMovie", 1448, 1448, { width: 1447, quality: 100 }],
    ["fullMovie", 1448, 1448, { width: 1447, quality: 100 }],
    ["fullDeepMovie", 1448, 1448, { width: 1447, quality: 100 }],
    ["pixelMovie", 1448, 1448, { width: 1447, quality: 100 }, { width: 1447, format: "png" }],
];

// What some others need on the heap, in MB: with the least memory, and without an attempt to save some.
export const exact = [
    ["png", 3000, 2000, { width: 2000 }, 11.1, 26.2],
    ["gray", 3000, 2000, { width: 1000 }, 2.9, 7.4],
    ["noise", 1200, 1200, {}, 11.6, 16],
    ["noise", 1200, 1200, { quality: 100 }, 11.6, 25.2],
    ["noise", 1200, 1200, { width: 1000, quality: 70 }, 9.9, 12.2],
    ["noise", 700, 700, { format: "png" }, 4.5, 4.5],
    ["noise", 700, 700, { format: "jpeg", quality: 100 }, 4, 6.4],
    ["noise", 90, 70, { width: 60 }, 0.1, 0.3],
    ["profilePng", 900, 700, { width: 800 }, 5.3, 10.1],
    ["interlaced", 500, 400, { width: 300 }, 1.2, 1.9],
    ["interlaced", 2000, 1500, { width: 1500 }, 13, 19.8],
    ["deep", 1200, 1000, { width: 1100 }, 4.3, 10.6],
    ["deepInterlaced", 1200, 1000, { width: 60 }, 2.7, 2.7],
    ["jpeg", 3000, 2000, { width: 2000 }, 14.8, 4.8],
    ["jpeg", 3000, 2000, { width: 2000, format: "jpeg" }, 8.9, 9.1],
    ["jpeg", 3000, 2000, { width: 1500, quality: 100 }, 6.2, 15.2],
    ["progressive", 3000, 2000, { width: 2000, format: "png" }, 15.8, 15.8],
    ["progressive", 6000, 4000, { width: 1500 }, 8.4, 6.8],
    ["scans", 1200, 800, { width: 1000 }, 4.6, 4.6],
    ["turnedJpeg", 1200, 800, { width: 500 }, 4, 4],
    ["profileJpeg", 1200, 800, { width: 1000 }, 4.5, 1.9],
    ["grain", 1000, 1000, {}, 6.9, 8.0],
    ["grain", 1000, 1000, { quality: 100 }, 9.8, 21.9],
    ["rare", 1200, 1200, { width: 1000 }, 9.4, 10.6],
    ["webp", 2000, 1500, { width: 1500 }, 8.5, 17],
    ["profileWebp", 1200, 1000, { width: 1000 }, 5.3, 9.3],
    ["groups", 16, 16, {}, 0.1, 0.8],
    ["manyGroups", 1000, 900, { width: 800 }, 7.2, 7.2],
    ["lossy", 1000, 900, { width: 800 }, 4.9, 9.9],
    ["lossless", 1000, 900, { width: 800 }, 9.8, 9.8],
    ["single", 2000, 1500, { width: 1500 }, 8.5, 17],
    ["gif", 2000, 1500, { width: 1500 }, 9.9, 17.1],
    ["gif", 900, 900, { width: 700 }, 2.9, 5.7],
    ["bmp", 1200, 1000, { width: 1100 }, 8.9, 10.6],
    ["onePng", 1200, 1000, { width: 1100 }, 6.6, 10.6],
    ["posterPng", 1200, 1000, { width: 1100 }, 14.5, 14.5],
    ["tiff", 1200, 1000, { width: 1100 }, 5.6, 10.6],
    ["tiffPixar", 1200, 1000, { width: 1100 }, 4.7, 10.6],
    ["tiffLzw", 1200, 1000, { width: 1100 }, 13.4, 13.4],
    ["tiffPlanes", 1200, 1000, { width: 1100 }, 24.2, 24.2],
    ["tiffBaseline", 1200, 1000, { width: 1100 }, 5.6, 1.9],
    ["tiffPart", 1200, 1000, { width: 1100 }, 8.9, 10.6],
    ["tiffWebp", 1200, 1000, { width: 1100 }, 5.5, 10.6],
    ["tiffTile", 1200, 1000, { width: 1100 }, 8.9, 10.6],
    ["tiffJpeg", 1200, 1000, { width: 1100 }, 8.9, 10.6],
    ["tiffRgb", 1200, 1000, { width: 1100 }, 5.6, 10.6],
    ["tiffOld", 1200, 1000, { width: 1100 }, 5.6, 1.9],
    ["tiffLuv", 1200, 1000, { width: 1100 }, 4.5, 10.7],
    ["pixels", 1200, 1000, { width: 1100, format: "rgba" }, 8.9, 8.9],
    ["slides", 1200, 1000, {}, 19.1, 13.8],
    ["colorfulSlides", 1200, 1000, { width: 1000, quality: 80 }, 22.5, 4.4],
    ["slides", 1200, 1000, { width: 1000, quality: 100 }, 29.2, 13],
    ["slides", 1200, 1000, { width: 700, format: "png" }, 21, 4.9],
    ["restored", 1200, 1000, { width: 1000 }, 27.3, 16.9],
    ["restored", 1200, 1000, { width: 700, format: "png" }, 25.8, 9.7],
    ["growing", 1200, 1000, {}, 33.5, 24.5],
    ["frames", 1200, 1000, {}, 23.6, 18.6],
    ["frames", 1200, 1000, { width: 1000, quality: 100 }, 24.6, 16.6],
    ["frames", 1200, 1000, { width: 700, format: "png" }, 20.5, 10.1],
    ["storm", 800, 800, { width: 600 }, 30.2, 27.2],
    ["storm", 800, 800, { quality: 100 }, 39.7, 32.2],
    ["storm", 800, 800, { format: "png" }, 28, 23.8],
    ["pngMovie", 1200, 1000, { width: 1000 }, 30.7, 24.1],
    ["pngMovie", 1200, 1000, { format: "png" }, 32.1, 25],
    ["deepMovie", 1200, 1000, { quality: 100 }, 32, 24.3],
    ["pixelMovie", 1200, 1000, { width: 1000 }, 23.1, 16.3],
];
