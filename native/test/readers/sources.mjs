// Random pictures for tests, and files with them
import { deflateSync, inflateSync } from "node:zlib";
import { apngOf, chunk, riff } from "../../../test/inputs.mjs";
import { randomGif } from "../../../test/screens.mjs";

export const many = (n, make) => Array.from({ length: n }, (_, i) => make(i));

// The list in parts of this size
export const parts = (list, size) => many(Math.ceil(list.length / size), i => list.slice(size * i, size * (i + 1)));

// Random numbers below n or between two others, random members of a list, something that happens so often, and random bytes
export function chance(seed) {
    const some = n => Math.floor((seed = Math.imul(1664525, seed) + 1013904223 >>> 0) * n / 2 ** 32);
    return {
        some, one: list => list[some(list.length)], between: (from, to) => from + some(to - from + 1), often: percent => some(1000) < 10 * percent,
        noise: n => Buffer.from(many(n, () => some(256))),
    };
}

// Pixels with noise, few colors, slopes or a single color. Alpha can be the same everywhere, or change with
// the place, or be less for a few pixels, or be anything. With `simple`, pixels are opaque or transparent, and have at most 255 colors.
export function pixels({ some, one }, w, h, { simple, opaque } = {}) {
    const color = () => [some(256), some(256), some(256)];
    const kind = some(4), alpha = opaque ? 0 : some(simple ? 4 : 5), colors = many(1 + some(80), color);
    const all = Buffer.alloc(4 * w * h), steps = [some(9) - 4, some(9) - 4, some(5) - 2], palette = many(255, color);
    let now = colors[0];
    for (let y = 0; y < h; y++)
        for (let x = 0; x < w; x++) {
            if (kind === 0) now = simple ? one(palette) : color();
            if (kind === 1 && !some(5)) now = one(colors);
            if (kind === 2) now = simple ? palette[steps[0] * x + steps[1] * y & 127] : steps.map((step, i) => colors[0][i] + step * x + steps[(i + 1) % 3] * y + some(2) & 255);
            all.set([...now, [255, 255, x + y & 4 ? 255 : 0, some(20) ? 255 : some(simple ? 1 : 256), some(256)][alpha]], 4 * (w * y + x));
        }
    return all;
}

// A picture or an animation: its size, how often it plays, and its frames. Each of these has a place, pixels, a delay as
// a fraction of a second, what happens to it afterwards (0 it stays, 1 it goes, 2 what was there before comes back), and
// whether it hides everything behind it (blend = 0). The first one covers everything. With `even`, all places are even.
export function movie(random, count, { side = 48, even, ...rest } = {}) {
    const { some, one } = random, w = 1 + some(side), h = 1 + some(side), frames = [];
    while (frames.length < count) {
        const [x, y] = [w, h].map(side => frames.length ? some(side) & (even ? ~1 : ~0) : 0);
        const [across, down] = frames.length ? [1 + some(w - x), 1 + some(h - y)] : [w, h];
        frames.push({ x, y, w: across, h: down, pixels: some(9) ? pixels(random, across, down, rest) : Buffer.alloc(4 * across * down, rest.opaque && 255),
            delay: some(300), unit: one([10, 100, 1000]), gone: some(3), blend: some(2) });
    }
    return { w, h, frames, plays: some(4), profile: some(3) ? undefined : profile(random), orientation: some(3) ? 1 : 1 + some(8) };
}

// An opaque animation in which much stays the same, like that of a screen. All frames can share a palette.
export function recording({ some }, side) {
    const { w, h, colors, frames } = randomGif(some, { opaque: true, most: side });
    return { w, h, plays: some(4), shared: some(2), frames: frames.map(({ x, y, w, h, indices, delay }) =>
        ({ x, y, w, h, pixels: Buffer.from([...indices].flatMap(i => [...colors[i], 255])), delay, unit: 100, gone: 0, blend: 0 })) };
}

// A profile for RGB without any tags
function profile({ some }) {
    const data = Buffer.alloc(132 + 4 * some(30));
    data.writeUInt32BE(data.length);
    data.write("RGB ", 16);
    data.write("acsp", 36);
    return data;
}

/* ---- PNG ---- */

const signature = Buffer.from("89504e470d0a1a0a", "hex");
const u32 = (...values) => Buffer.concat(values.map(n => {
    const bytes = Buffer.alloc(4);
    bytes.writeUInt32BE(n);
    return bytes;
}));
const rowsOf = ({ w, h, pixels }) => Buffer.concat(Array.from({ length: h }, (_, y) => Buffer.concat([Buffer.alloc(1), pixels.subarray(4 * w * y, 4 * w * (y + 1))])));

export function pngFile({ w, h, frames, plays, profile, orientation = 1 }) {
    const chunks = [];
    if (profile) chunks.push(chunk("iCCP", Buffer.concat([Buffer.from("a\0\0"), deflateSync(profile)])));
    // A directory with a single number
    if (orientation > 1) chunks.push(chunk("eXIf", Buffer.from(`4d4d002a00000008000101120003000000010${"00"}${orientation}000000000000`, "hex")));
    if (frames.length > 1) return apngOf(w, h, { frames: frames.map(f => ({ ...f, rows: rowsOf(f) })), plays, chunks });
    return Buffer.concat([signature, chunk("IHDR", Buffer.concat([u32(w, h), Buffer.from([8, 6, 0, 0, 0])])), ...chunks,
        chunk("IDAT", deflateSync(rowsOf(frames[0]))), chunk("IEND")]);
}

// What a PNG file with up to 8 bits shows after each of its frames, as RGBA. Our own ones never restore anything.
export function readPng(file) {
    const size = [file.readUInt32BE(16), file.readUInt32BE(20)], depth = file[24], type = file[25], frames = [];
    let palette, clear = Buffer.alloc(0), frame = { place: [...size, 0, 0], blend: 0, data: [] };
    for (let at = 8; at < file.length; at += file.readUInt32BE(at) + 12) {
        const name = file.toString("latin1", at + 4, at + 8), data = file.subarray(at + 8, at + 8 + file.readUInt32BE(at));
        if (name === "PLTE") palette = data;
        if (name === "tRNS") clear = data;
        if (name === "fcTL") frame = { place: [4, 8, 12, 16].map(i => data.readUInt32BE(i)), blend: data[25], data: [] };
        if (name === "IDAT" || name === "fdAT") {
            if (!frame.data.length) frames.push(frame);
            frame.data.push(name === "IDAT" ? data : data.subarray(4));
        }
    }
    const samples = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 }[type], [w, h] = size, most = (1 << depth) - 1, unit = Math.ceil(samples * depth / 8);
    // The pixel in a file as RGBA
    const pixel = {
        0: ([gray]) => [gray, gray, gray, most].map(v => v * 255 / most), 2: ([r, g, b]) => [r, g, b, 255], 4: ([gray, a]) => [gray, gray, gray, a], 6: all => all,
        3: ([i]) => [...palette.subarray(3 * i, 3 * i + 3), clear[i] ?? 255],
    }[type];
    if (!pixel || depth > 8 || file[28]) throw new Error("This reader only knows files with up to 8 bits that aren't interlaced.");
    let screen = Buffer.alloc(4 * w * h);
    return frames.map(({ place: [columns, rows, left, top], blend, data }) => {
        const all = inflateSync(Buffer.concat(data)), line = 1 + Math.ceil(samples * depth * columns / 8);
        screen = Buffer.from(screen);
        for (let y = 0; y < rows; y++) {
            const filter = all[y * line];
            for (let i = y * line + 1; i < (y + 1) * line; i++) {
                const first = i - y * line <= unit, a = first ? 0 : all[i - unit], b = y ? all[i - line] : 0, c = first || !y ? 0 : all[i - line - unit];
                const [pa, pb, pc] = [b - c, a - c, a + b - 2 * c].map(Math.abs);
                all[i] += [0, a, b, a + b >> 1, pa <= pb && pa <= pc ? a : pb <= pc ? b : c][filter];
            }
            for (let x = 0; x < columns; x++) {
                const at = samples * depth * x, from = y * line + 1 + (at >> 3);
                // Only pixels with a single sample share a byte.
                const color = pixel(depth < 8 ? [all[from] >> 8 - depth - at % 8 & most] : [...all.subarray(from, from + samples)]);
                if (blend && color[3] === 0) continue;
                if (blend && color[3] !== 255) throw new Error("Our files don't mix colors.");
                screen.set(color, 4 * ((top + y) * w + left + x));
            }
        }
        return { w, h, pixels: screen };
    });
}

/* ---- WebP ---- */

const u24 = (...values) => Buffer.from(values.flatMap(n => [n & 255, n >> 8 & 255, n >> 16]));
const container = (...chunks) => riff("RIFF", Buffer.concat([Buffer.from("WEBP"), ...chunks]));
const header = (flags, w, h) => riff("VP8X", Buffer.concat([Buffer.from([flags, 0, 0, 0]), u24(w - 1, h - 1)]));

// The frames of a WebP file: their places, whether they have losses, and a file for each one alone
export function webpFrames(file, w, h) {
    const frames = [];
    let place = [0, 0, w, h], alpha;
    for (let at = 12, size; at < file.length; at += 8 + size + (size & 1)) {
        const name = file.toString("latin1", at, at + 4), data = file.subarray(at + 8, at + 8 + file.readUInt32LE(at + 4));
        size = data.length;
        if (name === "ANMF") {
            const [x, y, across, down] = [0, 3, 6, 9].map(i => data.readUIntLE(i, 3));
            place = [2 * x, 2 * y, across + 1, down + 1];
            size = 16;             // the picture inside comes next
        }
        if (name === "ALPH") alpha = data;
        if (name !== "VP8 " && name !== "VP8L") continue;
        const parts = alpha ? [header(16, place[2], place[3]), riff("ALPH", alpha)] : [];
        frames.push({ place, lossy: name === "VP8 ", file: container(...parts, riff(name, data)) });
        alpha = undefined;
    }
    return frames;
}

// An animation of other files, whose places are even
export function webpFile({ w, h, frames, plays }) {
    const chunks = file => {
        const all = [];
        for (let at = 12; at < file.length; at += 8 + file.readUInt32LE(at + 4) + 1 & ~1)
            if (file.toString("latin1", at, at + 4) !== "VP8X") all.push(file.subarray(at, at + 8 + file.readUInt32LE(at + 4) + 1 & ~1));
        return all;
    };
    return container(header(18, w, h), riff("ANIM", Buffer.from([0, 0, 0, 0, plays, 0])), ...frames.map(f => riff("ANMF", Buffer.concat([
        u24(f.x / 2, f.y / 2, f.w - 1, f.h - 1, Math.round(1000 * f.delay / f.unit)), Buffer.from([(f.gone === 1) + 2 * !f.blend]), ...chunks(f.file)]))));
}

/* ---- GIF and BMP ---- */

// Frames with opaque and transparent pixels, and at most 255 colors in each one, or in all of them if they are `shared`
export function gifFile({ w, h, frames, plays, shared }) {
    const u16 = n => [n & 255, n >> 8], parts = [], fresh = () => ({ colors: new Map(), palette: Buffer.alloc(768) }), one = fresh();
    if (plays !== 1) parts.push(Buffer.from([33, 255, 11, ...Buffer.from("NETSCAPE2.0"), 3, 1, ...u16(plays && plays - 1), 0]));
    for (const f of frames) {
        const { colors, palette } = shared ? one : fresh(), codes = [];
        for (let i = 0; i < f.pixels.length; i += 4) {
            const key = f.pixels[i + 3] ? f.pixels.readUInt32BE(i) >>> 8 : -1;
            if (key >= 0 && !colors.has(key)) {
                palette.writeUIntBE(key, 3 * colors.size, 3);
                colors.set(key, colors.size);
            }
            // The table of the decoder starts again before it needs codes with more than 9 bits.
            if (i % 1000 === 0) codes.push(256);
            codes.push(key < 0 ? 255 : colors.get(key));
        }
        if (colors.size > 255) throw new Error("There are too many colors.");
        const bits = Buffer.alloc(((codes.length + 1) * 9 + 7) >> 3);
        [...codes, 257].forEach((code, i) => {
            const at = 9 * i;
            bits[at >> 3] |= code << (at & 7);
            bits[(at >> 3) + 1] |= code >> 8 - (at & 7);
        });
        parts.push(Buffer.from([33, 249, 4, f.gone + 1 << 2 | 1, ...u16(Math.round(100 * f.delay / f.unit)), 255, 0, 44, ...[f.x, f.y, f.w, f.h].flatMap(u16), shared ? 0 : 0x87]),
            shared ? Buffer.alloc(0) : palette, Buffer.from([8]));
        for (let i = 0; i < bits.length; i += 255) parts.push(Buffer.from([Math.min(255, bits.length - i)]), bits.subarray(i, i + 255));
        parts.push(Buffer.from([0]));
    }
    return Buffer.concat([Buffer.from([...Buffer.from("GIF89a"), ...u16(w), ...u16(h), shared ? 0xf7 : 0, 0, 0]), ...shared ? [one.palette] : [], ...parts, Buffer.from([59])]);
}

// An opaque picture with 24 bits for each pixel, from bottom to top
export function bmpFile({ w, h, frames: [{ pixels }] }) {
    const line = 3 * w + 3 & ~3, file = Buffer.alloc(54 + line * h);
    file.write("BM");
    [[2, file.length], [10, 54], [14, 40], [18, w], [22, h], [26, 24 << 16 | 1], [34, line * h]].forEach(([at, value]) => file.writeUInt32LE(value, at));
    for (let y = 0; y < h; y++)
        for (let x = 0; x < w; x++)
            for (let i = 0; i < 3; i++) file[54 + line * (h - 1 - y) + 3 * x + i] = pixels[4 * (w * y + x) + 2 - i];
    return file;
}
