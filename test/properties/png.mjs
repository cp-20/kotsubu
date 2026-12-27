// PNG files: a strict reader for those that we write, and a writer for all forms that a file can have. Pixels are words with red in the lowest byte.
import { crc32, deflateSync, inflateSync } from "node:zlib";
import { insist } from "./webp.mjs";

const signature = Buffer.from("89504e470d0a1a0a", "hex"), samplesIn = [1, , 3, 1, 2, , 4];
// The first column and row of each pass of an interlaced file, and the steps to the next ones
const passes = [[0, 0, 8, 8], [4, 0, 8, 8], [0, 4, 4, 8], [2, 0, 4, 4], [0, 2, 2, 4], [1, 0, 2, 2], [0, 1, 1, 2]];
const paeth = (a, b, c) => {
    const pa = Math.abs(b - c), pb = Math.abs(a - c), pc = Math.abs(a + b - 2 * c);
    return pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
};

/* ---- Reading ---- */

/** The pixels of one picture from its data */
function pixelsOf(data, w, h, { type, depth, palette, clear }) {
    const samples = samplesIn[type], line = Math.ceil(w * samples * depth / 8), unit = Math.ceil(samples * depth / 8), pixels = new Uint32Array(w * h);
    const { buffer: all, engine } = inflateSync(data, { info: true });
    insist(engine.bytesWritten === data.length && all.length === h * (line + 1), "the data has all rows, and nothing else");
    for (let y = 0, at = 0; y < h; y++, at += line + 1) {
        const filter = all[at], above = at - line - 1;
        insist(filter < 5, "there are five filters");
        for (let i = 1; filter && i <= line; i++) {
            const a = i > unit ? all[at + i - unit] : 0, b = y ? all[above + i] : 0;
            all[at + i] += filter === 1 ? a : filter === 2 ? b : filter === 3 ? a + b >> 1 : paeth(a, b, y && i > unit ? all[above + i - unit] : 0);
        }
        for (let x = 0; x < w; x++) {
            const i = at + 1 + x * samples;
            let word;
            if (type === 6) word = all[i] | all[i + 1] << 8 | all[i + 2] << 16 | all[i + 3] << 24;
            else if (type === 2) word = all[i] | all[i + 1] << 8 | all[i + 2] << 16 | 255 << 24;
            else if (type === 4) word = all[i] * 0x10101 | all[i + 1] << 24;
            else {
                const v = all[at + 1 + (x * depth >> 3)] >> 8 - depth - (x * depth & 7) & (1 << depth) - 1;
                insist(type === 0 || 3 * v < palette.length, "each index has a color");
                word = type ? palette[3 * v] | palette[3 * v + 1] << 8 | palette[3 * v + 2] << 16 | (clear?.[v] ?? 255) << 24 : v * 255 / ((1 << depth) - 1) * 0x10101 | 255 << 24;
            }
            pixels[y * w + x] = word;
        }
        const rest = -w * samples * depth & 7;
        insist(!rest || !(all[at + line] & (1 << rest) - 1), "the unused bits of a row are 0");
    }
    return pixels;
}

/** A file: { w, h, moving, plays, profile, frames }. A frame has { x, y, w, h, time, gone, blend, pixels }, like those of readWebp(). */
export function readPng(file) {
    insist(signature.equals(file.subarray(0, 8)), "a file begins with its signature");
    const word = (data, at) => data.readUInt32BE(at), frames = [], names = [], format = {};
    let w, h, plays, profile, frame, order = 0;
    file = Buffer.from(file.buffer, file.byteOffset, file.length);
    for (let at = 8, size; at < file.length; at += 12 + size) {
        size = word(file, at);
        insist(at + 12 + size <= file.length, "a chunk ends inside of the file");
        const name = file.toString("latin1", at + 4, at + 8), data = file.subarray(at + 8, at + 8 + size);
        insist(crc32(file.subarray(at + 4, at + 8 + size)) === word(file, at + 8 + size), "a chunk has the right sum");
        names.push(name);
        if (name === "IHDR") {
            [w, h] = [word(data, 0), word(data, 4)], format.depth = data[8], format.type = data[9];
            insist(size === 13 && !data[10] && !data[11] && !data[12] && (format.depth === 8 || format.depth < 8 && (format.type === 0 || format.type === 3)), "our files have up to 8 bits and aren't interlaced");
            frame = { x: 0, y: 0, w, h, data: [] };
        } else if (name === "PLTE") format.palette = data;
        else if (name === "tRNS") format.clear = data;
        else if (name === "acTL") plays = word(data, 4);
        else if (name === "iCCP") profile = inflateSync(data.subarray(data.indexOf(0) + 2));
        else if (name === "fcTL") {
            insist(word(data, 0) === order++, "the parts of an animation are in order");
            const [across, down, x, y] = [4, 8, 12, 16].map(i => word(data, i));
            insist(across && down && x + across <= w && y + down <= h, "a frame is inside of the canvas");
            frame = { x, y, w: across, h: down, time: data.readUInt16BE(20) * 1000 / (data.readUInt16BE(22) || 100), gone: data[24], blend: !!data[25], data: [] };
        } else if (name === "IDAT" || name === "fdAT") {
            if (name === "fdAT") insist(word(data, 0) === order++, "the parts of an animation are in order");
            if (!frame.data.length) frames.push(frame);
            frame.data.push(name === "IDAT" ? data : data.subarray(4));
        } else insist(name === "IEND" && !size && at + 12 === file.length, `nobody needs the chunk ${name}`);
    }
    insist(names[0] === "IHDR" && names.at(-1) === "IEND" && frames.length, "a file has a start, pictures and an end");
    for (const f of frames) f.pixels = pixelsOf(Buffer.concat(f.data), f.w, f.h, format), delete f.data;
    return { w, h, moving: plays !== undefined, plays, profile, frames, ...format };
}

/** What each frame shows on the canvas, if no frame mixes colors */
export function screensOf({ w, h, frames }) {
    let screen = new Uint32Array(w * h);
    return frames.map(f => {
        const before = f.gone === 2 && screen.slice(), shown = screen;
        for (let y = 0; y < f.h; y++) for (let x = 0; x < f.w; x++) {
            const p = f.pixels[y * f.w + x], at = (f.y + y) * w + f.x + x;
            if (f.blend && p < 0x1000000) continue;
            insist(!f.blend || p >= 0xff000000 || shown[at] < 0x1000000, "our files don't mix colors");
            shown[at] = p;
        }
        screen = before || shown.slice();
        if (f.gone === 1) for (let y = f.y; y < f.y + f.h; y++) screen.fill(0, y * w + f.x, y * w + f.x + f.w);
        return shown;
    });
}

/* ---- Writing ---- */

const u32 = (...values) => { const all = Buffer.alloc(4 * values.length); values.forEach((v, i) => all.writeUInt32BE(v, 4 * i)); return all; };
export function chunk(name, data = Buffer.alloc(0)) {
    const all = Buffer.alloc(12 + data.length);
    all.writeUInt32BE(data.length), all.write(name, 4, "latin1"), all.set(data, 8), all.writeUInt32BE(crc32(all.subarray(4, 8 + data.length)), 8 + data.length);
    return all;
}
const words = pixels => Buffer.from(pixels.buffer, pixels.byteOffset, pixels.byteLength);

/** EXIF data with an orientation: in this order of bytes, with so many other tags in front of it, and with a directory that begins later. `other` is one that doesn't count,
 *  since it has another type or no meaning. */
export function exifOf(orientation, { little, more = 0, gap = 0, other } = {}) {
    const tags = [...Array.from({ length: more }, (_, i) => [0x100 + (i & 15), 3, i]), ...other ? [[274, other === "long" ? 4 : 3, other === "long" ? 6 : 9]] : [[274, 3, orientation]]], data = Buffer.alloc(8 + gap + 2 + 12 * tags.length + 4);
    const put = (v, at, n) => little ? data.writeUIntLE(v, at, n) : data.writeUIntBE(v, at, n);
    data.write(little ? "II" : "MM"), put(42, 2, 2), put(8 + gap, 4, 4), put(tags.length, 8 + gap, 2);
    tags.forEach(([tag, type, v], i) => { const at = 10 + gap + 12 * i; put(tag, at, 2), put(type, at + 2, 2), put(1, at + 4, 4), put(v, at + 8, type === 4 ? 4 : 2); });
    return data;
}

/** Which types and depths can have exactly these pixels, as [type, depth, how]. `how` has a palette or a color that is transparent. */
export function formsOf(pixels) {
    const forms = [[6, 8], [6, 16]], colors = new Map();
    let opaque = true, gray = true, clear;
    for (const p of pixels) {
        if (p < 0xff000000) opaque = false;
        if (p < 0xff000000 && (p >= 0x1000000 || clear !== undefined && clear !== p)) clear = null;
        else if (p < 0x1000000) clear = p;
        if ((p & 255) !== (p >>> 8 & 255) || (p & 255) !== (p >>> 16 & 255)) gray = false;
        if (colors.size < 257 && !colors.has(p)) colors.set(p, colors.size);
    }
    // A single transparent color, which no opaque pixel has. With 16 bits, such a pixel can still have other lower bytes.
    const key = clear !== undefined && clear !== null && !colors.has((clear | 0xff000000) >>> 0) && colors.size < 257 ? clear : undefined;
    if (opaque || key !== undefined) forms.push([2, 8, { key }]);
    if (opaque || clear !== undefined && clear !== null) forms.push([2, 16, { key: clear ?? undefined, close: key === undefined && !opaque }]);
    if (gray) {
        forms.push([4, 8], [4, 16]);
        if (opaque || key !== undefined) for (const depth of [1, 2, 4, 8, 16]) {
            const step = depth > 7 ? 1 : 255 / ((1 << depth) - 1);
            if ([...colors.keys()].every(p => colors.size < 257 && (p & 255) % step === 0)) forms.push([0, depth, { key }]);
        }
    }
    if (colors.size <= 256) for (const depth of [1, 2, 4, 8]) if (colors.size <= 1 << depth) forms.push([3, depth, { palette: colors }]);
    return forms;
}

/** The filtered rows of a picture. `filter(y)` chooses the filter of each row, and `rest` fills the bits that no pixel needs. */
function rowsOf(pixels, w, h, [type, depth, how = {}], { interlaced, filter = () => 0, rest = 0, low = 0 }) {
    if (how.close) low ||= 1;
    const samples = samplesIn[type], unit = Math.max(1, samples * depth >> 3), parts = [], bytes = words(pixels);
    // The lower byte of a sample with 16 bits, so that the nearest level with 8 bits is still v. The transparent color has v * 257, and no other pixel has.
    const deep = (v, i, k, clear) => { const d = clear ? 0 : low && ((i * 7 + k * 31) * low % 257 - 128 || 1); return v * 257 + (v === 0 ? Math.abs(d) : v === 255 ? -Math.abs(d) : d); };
    for (const [left, top, right, down] of interlaced ? passes : [[0, 0, 1, 1]]) {
        const across = Math.ceil((w - left) / right), line = Math.ceil(across * samples * depth / 8);
        let above;
        for (let y = top; y < h && across > 0; y += down) {
            const row = Buffer.alloc(line);
            for (let x = 0; x < across; x++) {
                const i = 4 * (y * w + left + x * right);
                if (type === 3 || depth < 8) {
                    const v = type ? how.palette.get(pixels[i / 4]) : bytes[i] / (255 / ((1 << depth) - 1));
                    row[x * depth >> 3] |= v << 8 - depth - (x * depth & 7);
                } else for (let k = 0; k < samples; k++) {
                    const v = bytes[i + (type === 4 && k ? 3 : k)];
                    if (depth === 8) row[x * samples + k] = v;
                    else row.writeUInt16BE(how.key !== undefined ? deep(v, i / 4, k, pixels[i / 4] < 0x1000000) : deep(v, i / 4, k), 2 * (x * samples + k));
                }
            }
            row[line - 1] |= rest & (1 << (-across * samples * depth & 7)) - 1;
            const kind = filter(y), out = Buffer.alloc(line + 1);
            out[0] = kind;
            for (let i = 0; i < line; i++) {
                const a = i >= unit ? row[i - unit] : 0, b = above ? above[i] : 0;
                out[i + 1] = row[i] - (kind === 0 ? 0 : kind === 1 ? a : kind === 2 ? b : kind === 3 ? a + b >> 1 : paeth(a, b, above && i >= unit ? above[i - unit] : 0));
            }
            parts.push(out);
            above = row;
        }
    }
    return Buffer.concat(parts);
}

/** A file for a movie of `movie.frames`, all as { x, y, w, h, pixels, time, gone, blend }, or for a single picture. `form` comes from formsOf(), and the others
 *  are { interlaced, filter, rest, level, cuts, before }: `cuts` are places at which the data goes on in another chunk, as shares of it, and `before` and `after` more chunks. `low` chooses the lower
 *  bytes of samples with 16 bits, and `exif` how the orientation is written, see exifOf(). */
export function pngFile({ w, h, frames, plays = 0 }, form = [6, 8], { level = 1, cuts = [], before = [], after = [], profile, orientation = 1, exif, gamma, srgb, ...how } = {}) {
    const [type, depth, { palette, key } = {}] = form, chunks = [chunk("IHDR", Buffer.concat([u32(w, h), Buffer.of(depth, type, 0, 0, how.interlaced ? 1 : 0)]))];
    let order = 0;
    if (profile) chunks.push(chunk("iCCP", Buffer.concat([Buffer.from("p\0\0", "latin1"), deflateSync(profile)])));
    if (gamma) chunks.push(chunk("gAMA", u32(gamma)));
    if (srgb) chunks.push(chunk("sRGB", Buffer.of(1)));
    const turn = orientation > 1 || exif ? [chunk("eXIf", exifOf(orientation, exif))] : [];
    if (!exif?.last) chunks.push(...turn);
    chunks.push(...before.map(([name, data]) => chunk(name, data)));
    if (palette) {
        const colors = [...palette.keys()], alphas = colors.map(p => p >>> 24), last = alphas.findLastIndex(a => a < 255);
        chunks.push(chunk("PLTE", Buffer.from(colors.flatMap(p => [p & 255, p >>> 8 & 255, p >>> 16 & 255]))));
        if (last >= 0) chunks.push(chunk("tRNS", Buffer.from(alphas.slice(0, last + 1))));
    }
    if (key !== undefined) {
        const v = type ? [key & 255, key >>> 8 & 255, key >>> 16 & 255] : [depth < 8 ? (key & 255) / (255 / ((1 << depth) - 1)) : key & 255];
        chunks.push(chunk("tRNS", Buffer.from(v.flatMap(v => depth === 16 ? [v, v] : [0, v]))));
    }
    if (frames.length > 1) chunks.push(chunk("acTL", u32(frames.length, plays)));
    frames.forEach((f, i) => {
        if (frames.length > 1) {
            const end = Buffer.alloc(6);
            end.writeUInt16BE(f.time), end.writeUInt16BE(1000, 2), end[4] = f.gone ?? 0, end[5] = f.blend ? 1 : 0;
            chunks.push(chunk("fcTL", Buffer.concat([u32(order++, f.w, f.h, f.x, f.y), end])));
        }
        const data = deflateSync(rowsOf(f.pixels, f.w, f.h, form, how), { level }), places = [0, ...cuts.map(share => Math.floor(share * data.length)).sort((a, b) => a - b), data.length];
        for (let k = 1; k < places.length; k++) {
            const part = data.subarray(places[k - 1], places[k]);
            chunks.push(i ? chunk("fdAT", Buffer.concat([u32(order++), part])) : chunk("IDAT", part));
        }
    });
    return Buffer.concat([signature, ...chunks, ...after.map(([name, data]) => chunk(name, data)), ...exif?.last ? turn : [], chunk("IEND")]);
}
