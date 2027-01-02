// All bytes are generated here. Tests need no network or native codec.
import { deflateSync, crc32 } from "node:zlib";
import { colors, depth, fromStream, grid, heif, rotated, size } from "../native/test/readers/writers/heif.mjs";

function u32(n) {
    const bytes = Buffer.alloc(4);
    bytes.writeUInt32BE(n);
    return bytes;
}
// A part of a PNG file
export function chunk(name, data = Buffer.alloc(0)) {
    const tagged = Buffer.concat([Buffer.from(name), data]);
    return Buffer.concat([u32(data.length), tagged, u32(crc32(tagged))]);
}
export function png(w = 60, h = 40, noisy = false) {
    const rows = Buffer.alloc((w * 4 + 1) * h);
    let seed = 1;
    for (let y = 0; y < h; y++) {
        for (let x = 0; x < w; x++) {
            seed = (Math.imul(1664525, seed) + 1013904223) >>> 0;
            const p = y * (w * 4 + 1) + x * 4 + 1;
            if (noisy) rows.writeUInt32LE(seed, p);
            else rows.set([x * 7, y * 13, x ^ y, x === 0 ? 0 : 255], p);
        }
    }
    const header = Buffer.concat([u32(w), u32(h), Buffer.from([8, 6, 0, 0, 0])]);
    return Buffer.concat([Buffer.from("89504e470d0a1a0a", "hex"), chunk("IHDR", header),
        chunk("IDAT", deflateSync(rows)), chunk("IEND")]);
}

const colorType = samples => [0, 4, 2, 6][samples - 1];

// A PNG file with this many samples for a pixel, whose rows all have a filter. `value` gives the bytes behind it.
export function filtered(w, h, samples, filter, value = i => i * i >> 5) {
    const line = 1 + w * samples, rows = Buffer.alloc(line * h);
    for (let i = 0; i < rows.length; i++) rows[i] = i % line ? value(i, i % line - 1, Math.floor(i / line)) : filter;
    const header = Buffer.concat([u32(w), u32(h), Buffer.from([8, colorType(samples), 0, 0, 0])]);
    return Buffer.concat([Buffer.from("89504e470d0a1a0a", "hex"), chunk("IHDR", header),
        chunk("IDAT", deflateSync(rows)), chunk("IEND")]);
}

export function movie() {
    // The LZW stream resets before each pixel, so every code is three bits.
    const bytes = [...Buffer.from("GIF89a"), 2,0,2,0,128,0,0, 250,40,40, 50,210,80,
        33,255,11, ...Buffer.from("NETSCAPE2.0"), 3,1,3,0,0];
    for (const [color, delay] of [[0,4], [1,9], [0,5]]) {
        bytes.push(33,249,4,4,delay,0,0,0, 44,0,0,0,0,2,0,2,0,0, 2,4);
        const codes = [4,color,4,color,4,color,4,color,5];
        const bits = codes.reduce((a, k, i) => a | (k << (3 * i)), 0);
        bytes.push(bits, bits >>> 8, bits >>> 16, bits >>> 24, 0);
    }
    return Uint8Array.from([...bytes,59]);
}

export function stream(bytes, chunk = 211) {
    let offset = 0;
    return new ReadableStream({
        pull(controller) {
            if (offset === bytes.length) return controller.close();
            const end = Math.min(offset + chunk, bytes.length);
            controller.enqueue(bytes.subarray(offset, end));
            offset = end;
        }
    });
}

/* ---- Containers ---- */

// A TIFF file with its data from byte 8 on. All values are numbers with 32 bits.
export function tiff(tags, data) {
    const list = Object.entries(tags).map(([tag, value]) => [tag, [value].flat()]);
    const start = 8 + data.length + (data.length & 1), directory = Buffer.alloc(6 + 12 * list.length), more = [];
    directory.writeUInt16LE(list.length);
    list.forEach(([tag, values], i) => {
        const at = 2 + 12 * i;
        directory.writeUInt16LE(tag, at);
        directory.writeUInt16LE(4, at + 2);
        directory.writeUInt32LE(values.length, at + 4);
        directory.writeUInt32LE(values.length > 1 ? start + directory.length + 4 * more.length : values[0], at + 8);
        if (values.length > 1) more.push(...values);
    });
    const head = Buffer.from([73, 73, 42, 0, 0, 0, 0, 0]);
    head.writeUInt32LE(start, 4);
    return Buffer.concat([head, data, Buffer.alloc(data.length & 1), directory, Buffer.from(Uint32Array.from(more).buffer)]);
}

export function riff(name, data) {
    const size = Buffer.alloc(4);
    size.writeUInt32LE(data.length);
    return Buffer.concat([Buffer.from(name), size, data, Buffer.alloc(data.length & 1)]);
}
// An animation of simple WebP files with w × h pixels. The canvas can be larger.
export function animated(w, h, files, ms = 10, [across, down] = [w, h], [x, y] = [0, 0]) {
    const u24 = n => Buffer.from([n, n >> 8, n >> 16]), sides = (w, h) => Buffer.concat([u24(w - 1), u24(h - 1)]);
    return riff("RIFF", Buffer.concat([
        Buffer.from("WEBP"), riff("VP8X", Buffer.concat([Buffer.from([2, 0, 0, 0]), sides(across, down)])), riff("ANIM", Buffer.alloc(6)),
        ...files.map(file => riff("ANMF", Buffer.concat([u24(x / 2), u24(y / 2), sides(w, h), u24(ms), Buffer.alloc(1), file.subarray(12)]))),
    ]));
}

// A PNG file with frames of the same size. Each delay is a fraction.
export function apng(w, h, frames, delays, plays) {
    const u16 = n => Buffer.from([n >> 8, n & 255]);
    let next = 0;
    const parts = frames.flatMap((pixels, i) => {
        const rows = deflateSync(Buffer.concat(Array.from({ length: h }, (_, y) => Buffer.concat([Buffer.alloc(1), pixels.subarray(4 * w * y, 4 * w * (y + 1))]))));
        return [
            chunk("fcTL", Buffer.concat([u32(next++), u32(w), u32(h), u32(0), u32(0), ...delays[i].map(u16), Buffer.alloc(2)])),
            i ? chunk("fdAT", Buffer.concat([u32(next++), rows])) : chunk("IDAT", rows),
        ];
    });
    return Buffer.concat([Buffer.from("89504e470d0a1a0a", "hex"),
        chunk("IHDR", Buffer.concat([u32(w), u32(h), Buffer.from([8, 6, 0, 0, 0])])),
        chunk("acTL", Buffer.concat([u32(frames.length), u32(plays)])), ...parts, chunk("IEND")]);
}

// The same with any rectangles: { x, y, w, h, rows, delay, unit, gone, blend }.
// rows has the filter and the samples of each one. `poster` are rows of a still
// picture which isn't a frame, and `chunks` stand in front of the pixels. The
// pixels are in pieces of `size` bytes.
export function apngOf(w, h, { depth = 8, type = 6, interlaced = 0, frames, plays = 0, poster, chunks = [], size = Infinity }) {
    const u16 = n => Buffer.from([n >> 8, n & 255]);
    let next = 0;
    const pieces = (name, rows, numbered) => {
        const data = deflateSync(rows), list = [];
        for (let i = 0; i < data.length; i += size) {
            const part = data.subarray(i, i + size);
            list.push(chunk(name, numbered ? Buffer.concat([u32(next++), part]) : part));
        }
        return list;
    };
    const parts = poster ? pieces("IDAT", poster) : [];
    frames.forEach((f, i) => {
        parts.push(chunk("fcTL", Buffer.concat([...[next++, f.w, f.h, f.x, f.y].map(u32), u16(f.delay), u16(f.unit), Buffer.from([f.gone, f.blend])])));
        parts.push(...i || poster ? pieces("fdAT", f.rows, true) : pieces("IDAT", f.rows));
    });
    return Buffer.concat([Buffer.from("89504e470d0a1a0a", "hex"),
        chunk("IHDR", Buffer.concat([u32(w), u32(h), Buffer.from([depth, type, 0, 0, interlaced])])),
        chunk("acTL", Buffer.concat([u32(frames.length), u32(plays)])), ...chunks, ...parts, chunk("IEND")]);
}

/* ---- Files of 8 MiB, which is the most ---- */

// This much noise fills nearly all of such a file, because it doesn't get smaller there.
const mostNoise = 8340000;

// Noise, and zeros behind it if there is more room
export function noise(size, most = mostNoise) {
    const data = Buffer.alloc(size);
    for (let i = 0, seed = 1; i < Math.min(size, most); i++) data[i] = (seed = Math.imul(1664525, seed) + 1013904223 >>> 0) >>> 24;
    return data;
}

// An animated PNG file with three frames which go away again. Frame number `full` is noise,
// with as many rows as there is room for. A chunk that nobody knows has the rest. Only the
// upper halves of 16 bits are noise.
export function fullApng(w, h, { full, type = 2, depth = 8, chunks }) {
    const samples = w * (type === 6 ? 4 : 3), bytes = depth / 8, line = 1 + samples * bytes;
    const frame = (h, rows) => ({ x: 0, y: 0, w, h, rows, delay: 1, unit: 100, gone: 2, blend: 0 });
    const frames = Array(3).fill(frame(h, Buffer.alloc(line * h)));
    const count = Math.min(h, Math.floor(mostNoise / samples)), rows = Buffer.alloc(line * count);
    noise(samples * count).forEach((x, i) => rows[line * Math.floor(i / samples) + 1 + bytes * (i % samples)] = x);
    frames[full] = frame(count, rows);
    const file = apngOf(w, h, { type, depth, chunks, frames }), rest = Buffer.alloc(2 ** 23 - file.length - 12);
    return Buffer.concat([file.subarray(0, 33), chunk("reSt", rest), file.subarray(33)]);
}

/* ---- Pictures of one color in very small files ---- */

// A reader still needs the memory that depends on their size.

function flatPng(w, h, interlaced, samples = 4) {
    // The first column, the first row and the steps of each pass
    const passes = interlaced ? [[0, 0, 8, 8], [4, 0, 8, 8], [0, 4, 4, 8], [2, 0, 4, 4], [0, 2, 2, 4], [1, 0, 2, 2], [0, 1, 1, 2]]
        : [[0, 0, 1, 1]];
    const size = passes.reduce((sum, [x, y, dx, dy]) => {
        const across = Math.ceil((w - x) / dx), down = Math.ceil((h - y) / dy);
        return sum + (across > 0 && down > 0 ? (samples * across + 1) * down : 0);
    }, 0);
    const header = Buffer.concat([u32(w), u32(h), Buffer.from([8, colorType(samples), 0, 0, interlaced ? 1 : 0])]);
    return Buffer.concat([Buffer.from("89504e470d0a1a0a", "hex"), chunk("IHDR", header),
        chunk("IDAT", deflateSync(Buffer.alloc(size), { level: 1 })), chunk("IEND")]);
}

// Each scan has a zero for each block, or for each sample of a lossless file. A scan
// with one component leaves out the blocks behind the picture. In a progressive file,
// it has some of the 63 frequencies. In another file, there is one scan for all
// components, or for each one alone.
export function flatJpeg(w, h, { progressive, lossless, alone, bits = 8, sampling = [[2, 2], [1, 1], [1, 1]], some = 63 }) {
    const segment = (marker, bytes) => Buffer.from([255, marker, bytes.length + 2 >> 8, bytes.length + 2 & 255, ...bytes]);
    const most = [0, 1].map(i => Math.max(...sampling.map(x => x[i])));
    const side = lossless ? 1 : 8, every = [...sampling.keys()];
    const blocks = ([x, y]) => Math.ceil(Math.ceil(w * x / most[0]) / side) * Math.ceil(Math.ceil(h * y / most[1]) / side);
    const all = Math.ceil(w / side / most[0]) * Math.ceil(h / side / most[1]) * sampling.reduce((sum, [x, y]) => sum + x * y, 0);
    const scan = (list, first, last, count) => [
        segment(0xda, [list.length, ...list.flatMap(i => [i, 0]), first, last, 0]), Buffer.alloc(Math.ceil(count / 8))];
    // The end of a block takes a bit, too.
    const complete = (list, count) => lossless ? scan(list, 1, 0, count) : scan(list, 0, 63, 2 * count);
    const table = [1, ...Array(16).fill(0)];
    return Buffer.concat([
        Buffer.from([255, 0xd8]), segment(0xdb, [0, ...Array(64).fill(1)]),
        segment(progressive ? 0xc2 : lossless ? 0xc3 : bits > 8 ? 0xc1 : 0xc0,
            [bits, h >> 8, h & 255, w >> 8, w & 255, sampling.length, ...sampling.flatMap(([x, y], i) => [i, x << 4 | y, 0])]),
        segment(0xc4, [0, ...table]), segment(0xc4, [16, ...table]),
        ...progressive ? [scan(every, 0, 0, all), ...sampling.flatMap((x, i) =>
            Array.from({ length: 63 / some }, (_, k) => scan([i], k * some + 1, (k + 1) * some, blocks(x))))].flat()
            : alone ? sampling.flatMap((x, i) => complete([i], blocks(x))) : complete(every, all),
        Buffer.from([255, 0xd9]),
    ]);
}

// A gray JPEG file with a row of squares. Each one has the same color everywhere,
// because only its first level isn't zero.
export function squares(levels, { step = 8, marker = 0xc0, sampling = 0x11 } = {}) {
    const segment = (marker, bytes) => [255, marker, bytes.length + 2 >> 8, bytes.length + 2 & 255, ...bytes];
    let bits = "", last = 0;
    for (const level of levels) {
        const d = level - last, n = 32 - Math.clz32(Math.abs(d));
        bits += n.toString(2).padStart(4, "0") + (n ? (d < 0 ? d + (1 << n) - 1 : d).toString(2).padStart(n, "0") : "") + (marker === 0xc2 ? "" : "0");
        last = level;
    }
    const data = bits.match(/.{1,8}/g).flatMap(x => { const byte = parseInt(x.padEnd(8, "1"), 2); return byte === 255 ? [255, 0] : [byte]; });
    return Buffer.from([
        255, 0xd8, ...segment(0xdb, [0, ...Array(64).fill(step)]), ...segment(marker, [8, 0, 8, levels.length >> 5, levels.length << 3 & 255, 1, 1, sampling, 0]),
        ...segment(0xc4, [0, 0, 0, 0, 12, ...Array(12).fill(0), ...Array(12).keys()]), ...segment(0xc4, [16, 1, ...Array(16).fill(0)]),
        ...segment(0xda, [1, 1, 0, 0, marker === 0xc2 ? 0 : 63, 0]), ...data, 255, 0xd9,
    ]);
}

// Each LZW code stands for one pixel more than the one before. disposal tells
// how to remove a frame: 1 keeps it, and 3 restores what was there before.
function flatGif(w, h, frames, disposal = 1) {
    const bytes = [];
    let bits = 0, count = 0;
    function put(code, width) {
        bits |= code << count;
        for (count += width; count >= 8; count -= 8, bits >>>= 8) bytes.push(bits & 255);
    }
    for (let left = w * h; left;) {
        let width = 3;
        put(4, 12 * (left < w * h) || width);
        put(0, width);
        left--;
        for (let next = 6; left && next < 4096;) {
            const length = Math.min(left, next - 4);
            put(length === 1 ? 0 : length + 4, width);
            left -= length;
            if (++next === 1 << width && width < 12) width++;
            if (!left) put(5, width);
        }
        if (!left && w * h === 1) put(5, width);
    }
    if (count) bytes.push(bits);
    const blocks = [];
    for (let i = 0; i < bytes.length; i += 255) blocks.push(Buffer.from([Math.min(255, bytes.length - i), ...bytes.slice(i, i + 255)]));
    const frame = Buffer.concat([Buffer.from([33, 249, 4, disposal << 2, 1, 0, 0, 0, 44, 0, 0, 0, 0, w & 255, w >> 8, h & 255, h >> 8, 0, 2]),
        ...blocks, Buffer.from([0])]);
    return Buffer.concat([Buffer.from("GIF89a"), Buffer.from([w & 255, w >> 8, h & 255, h >> 8, 128, 0, 0, 9, 99, 200, 1, 2, 3]),
        ...Array(frames).fill(frame), Buffer.from([59])]);
}

// Each frame covers more of the picture than the one before.
export function growing(w, h, frames) {
    const list = Array.from({ length: frames }, (_, i) => flatGif(Math.floor((w - 9) * (i + 1) / frames), Math.floor(h * (i + 1) / frames), 1));
    const start = Buffer.from(list[0].subarray(0, 19));
    start.set([w & 255, w >> 8, h & 255, h >> 8], 6);
    return Buffer.concat([start, ...list.map(file => file.subarray(19, -1)), Buffer.from([59])]);
}

// A code with only one symbol takes no bits.
function flatWebp(w, h, red = 90) {
    let bits = 0n, count = 0n;
    const put = (value, width) => { bits |= BigInt(value) << count; count += BigInt(width); };
    for (const [value, width] of [[0x2f, 8], [w - 1, 14], [h - 1, 14], [0, 1 + 3], [0, 3]]) put(value, width);
    for (const symbol of [red, 200, 40, 255]) { put(5, 3); put(symbol, 8); }
    put(1, 4);
    const data = Buffer.from(bits.toString(16).padStart(2 * Math.ceil(Number(count) / 8), "0"), "hex").reverse();
    return riff("RIFF", Buffer.concat([Buffer.from("WEBP"), riff("VP8L", data)]));
}

// One strip with all of the data
function flatTiff(w, h, data, { compression = 1, type = 1, samples = 1 }) {
    return tiff({ 256: w, 257: h, 258: 8, 259: compression, 262: type, 273: 8, 277: samples, 278: h, 279: data.length }, data);
}

export const flat = {
    png: (w, h) => flatPng(w, h, false), interlaced: (w, h) => flatPng(w, h, true), gray: (w, h) => flatPng(w, h, false, 1),
    jpeg: (w, h) => flatJpeg(w, h, {}), progressive: (w, h) => flatJpeg(w, h, { progressive: true }),
    // More samples for a color than for the brightness are very unusual, and so are 190 scans.
    rare: (w, h) => flatJpeg(w, h, { progressive: true, some: 1, sampling: [[1, 1], [2, 2], [1, 1]] }),
    scans: (w, h) => flatJpeg(w, h, { progressive: true, some: 1 }),
    tiff: (w, h) => flatTiff(w, h, Buffer.alloc(w * h, 77), {}),
    // White rows of group 4 have a bit each.
    tiffFax: (w, h) => tiff({ 256: w, 257: h, 258: 1, 259: 4, 262: 0, 273: 8, 277: 1, 278: h, 279: Math.ceil(h / 8) }, Buffer.alloc(Math.ceil(h / 8), 255)),
    // With other files inside
    tiffJpeg: (w, h) => flatTiff(w, h, flatJpeg(w, h, { progressive: true, sampling: Array(4).fill([1, 1]) }),
        { compression: 7, type: 5, samples: 4 }),
    tiffWebp: (w, h) => flatTiff(w, h, flatWebp(w, h), { compression: 50001, type: 2, samples: 3 }),
    gif: (w, h) => flatGif(w, h, 1), movie: flatGif,
    webp: flatWebp, animated: (w, h, frames, ms) => animated(w, h, Array(frames).fill(flatWebp(w, h)), ms),
};
export const svg = new TextEncoder().encode(
    '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 30 20">  <rect width="30" height="20" fill="#ff0000" />  </svg>');

/* ---- Animations with small changes ---- */

// Files with frames of a single color: { x, y, w, h, other, gone }. `other` chooses one of two colors. gone is 1 if the place of a frame becomes transparent,
// and 2 if what was there comes back. WebP files don't have that, so it's 1 there.
const short = n => [n & 255, n >> 8], three = n => Buffer.from([n, n >> 8, n >> 16]);
export const flatMovie = {
    gif: (w, h, frames) => Buffer.concat([Buffer.from("GIF89a"), Buffer.from([...short(w), ...short(h)]), flatGif(1, 1, 1).subarray(10, 19),
        ...frames.map(f => {
            const one = Buffer.from(flatGif(f.w, f.h, 1, 1 + (f.gone ?? 0)).subarray(19, -1));
            one.set([...short(f.x), ...short(f.y)], 9);
            // With a table of its own, the first color is another one.
            one[17] = f.other ? 128 : 0;
            return f.other ? Buffer.concat([one.subarray(0, 18), Buffer.from([200, 30, 90, 4, 5, 6]), one.subarray(18)]) : one;
        }), Buffer.from([59])]),
    png: (w, h, frames) => apngOf(w, h, { depth: 1, type: 0, frames: frames.map(f => ({ ...f, rows: Buffer.concat(Array(f.h).fill(Buffer.from([0, ...Array(Math.ceil(f.w / 8)).fill(f.other ? 255 : 0)]))), delay: 1, unit: 100, gone: f.gone ?? 0, blend: 0 })) }),
    webp: (w, h, frames) => riff("RIFF", Buffer.concat([
        Buffer.from("WEBP"), riff("VP8X", Buffer.concat([Buffer.from([2, 0, 0, 0]), three(w - 1), three(h - 1)])), riff("ANIM", Buffer.alloc(6)),
        ...frames.map(f => riff("ANMF", Buffer.concat([three(f.x / 2), three(f.y / 2), three(f.w - 1), three(f.h - 1), three(10), Buffer.from([2 | !!f.gone]), flatWebp(f.w, f.h, f.other ? 20 : 90).subarray(12)]))),
    ])),
};

// The pixels that such frames count with, before and after they are reduced to W × H, see docs/api.md
export function countFrames(w, h, W, H, frames) {
    // The new pixels which are at least partly above the old ones
    const above = (start, end, from, to) => Math.ceil(end * to / from) - Math.floor(start * to / from);
    return frames.reduce(([source, result], f, i) => {
        const last = frames[i - 1];
        let [left, top, right, bottom] = i ? [f.x, f.y, f.x + f.w, f.y + f.h] : [0, 0, w, h];
        if (last?.gone) [left, top, right, bottom] = [Math.min(left, last.x), Math.min(top, last.y), Math.max(right, last.x + last.w), Math.max(bottom, last.y + last.h)];
        const count = (w, h, part) => Math.min(w * h, part + Math.floor(w * h / 16));
        return [source + count(w, h, (right - left) * (bottom - top)), result + count(W, H, above(left, right, w, W) * above(top, bottom, h, H))];
    }, [0, 0]);
}

// One solid red 64 × 40 frame that is rotated, encoded by x265 with ctu=32 and info=0.
export const hevc = Buffer.from("AAAAAUABDAH//wFgAAADAJAAAAMAAAMAHpWYCQAAAAFCAQEBYAAAAwCQAAADAAADAB6gIIKWWVmuTK8BaAgAAAMACAAAAwAIQAAAAAFEAcFz0IkAAAEoAa8TgPUko//klR/9heeHrue/cVVuyskdcXA=", "base64");
const { data, decoder } = fromStream(hevc, 1, 8);
export const heic = heif([{ type: "hvc1", data, properties: [
    size(64, 40), depth(3, 8), colors(1, 13, 6, false), decoder, rotated(1),
] }], "heic");

/** A photo like those of phones: 2.2 megapixels that consist of cells. Here, all of these are the same one. `more` are properties of the whole picture. */
export function phone(...more) {
    const shared = [depth(3, 8), colors(1, 13, 6, false)], [across, down] = [24, 36], [w, h] = [64 * across - 10, 40 * down - 6];
    return heif([{ type: "grid", data: grid(down, across, w, h), properties: [size(w, h), ...shared, ...more], uses: { dimg: Array(across * down).fill(2) } },
        { type: "hvc1", data, properties: [size(64, 40), ...shared, decoder], hidden: true }], "heic");
}
