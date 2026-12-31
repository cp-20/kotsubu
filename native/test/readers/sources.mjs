// Random pictures for tests, and files with them
import { AsyncLocalStorage } from "node:async_hooks";
import { createHash } from "node:crypto";
import { deflateSync, inflateSync } from "node:zlib";
import { apngOf, chunk, riff } from "../../../test/inputs.mjs";
import { randomGif } from "../../../test/screens.mjs";

export const many = (n, make) => Array.from({ length: n }, (_, i) => make(i));

// The list in parts of this size
export const parts = (list, size) => many(Math.ceil(list.length / size), i => list.slice(size * i, size * (i + 1)));

// The member of a list that `each` in programs.mjs works on: { waited }
export const member = new AsyncLocalStorage();

// Random numbers below n or between two others, random members of a list, something that happens so often, and random bytes.
// After a function for `each` has waited, it needs its own numbers. Shared ones would change with the speed of the others.
export function chance(seed) {
    const own = member.getStore();
    const some = n => {
        if (!own && member.getStore()?.waited) throw new Error("these random numbers would be others the next time");
        return Math.floor((seed = Math.imul(1664525, seed) + 1013904223 >>> 0) * n / 2 ** 32);
    };
    return {
        some, one: list => list[some(list.length)], between: (from, to) => from + some(to - from + 1), often: percent => some(1000) < 10 * percent,
        noise: n => Buffer.from(many(n, () => some(256))),
        // Go on with the numbers of another seed. So an example of a writer with numbers of its own can come again.
        again: next => { seed = next; },
    };
}

// The numbers for a test that usually begins with this seed. SEED=2, 3, ... in the environment gives other files, for longer searches.
export const chanceFor = usual => chance(usual + Math.imul((process.env.SEED ?? 1) - 1, 2654435761) >>> 0);

// The own numbers of a member of a list. Those from `chance` would start almost the same for seeds that are close.
export const ownChance = (seed, i) => chance(createHash("sha256").update(`${seed} ${i}`).digest().readUInt32LE());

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

// The size of a random picture: sides up to this number, or a given width and height
const sizeOf = (some, side) => Array.isArray(side) ? side : [1 + some(side), 1 + some(side)];

// A picture or an animation: its size, how often it plays, and its frames. Each of these has a place, pixels, a delay as
// a fraction of a second, what happens to it afterwards (0 it stays, 1 it goes, 2 what was there before comes back), and
// whether it hides everything behind it (blend = 0). The first one covers everything. With `even`, all places are even.
export function movie(random, count, { side = 48, even, ...rest } = {}) {
    const { some, one } = random, [w, h] = sizeOf(some, side), frames = [];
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

// An animation with noise, like a film, in which much looks the same. A square moves, or everything gets brighter, slowly or at
// once. Some columns can be transparent. If it has to have `few` colors, a frame has fewer than 256, as a GIF file needs.
export function film({ some, one }, side, opaque, few) {
    const [most] = [side].flat();
    // In a part of some films, red and green pixels of the same brightness change places, and every other one can be faint.
    const faint = !opaque && !few && !some(3) && { alpha: one([1, 16, 128, 255]), x: some(most >> 1), y: some(most >> 1), across: 8 + some(24), down: 2 + some(12) };
    const [w, h] = sizeOf(some, side), noise = 1 + some(6), slope = one([0, 0, 1, 2, 9]), square = 1 + some(12), clear = opaque || some(2) ? 0 : some(w), frames = [];
    for (let k = 0; k < 3 + some(5); k++) {
        const data = Buffer.alloc(4 * w * h, 255), still = k && some(3) ? frames[k - 1].pixels : undefined;
        for (let y = 0, at = 0; y < h; y++) for (let x = 0; x < w; x++, at += 4) {
            const all = 60 + 16 * ((x >> 3) + (y >> 3) & 7) + slope * k + some(2 * noise + 1) - noise;
            const light = few && (slope > 1 || noise > 3) ? all & ~1 : all;
            if (faint && x >= faint.x && x < faint.x + faint.across && y >= faint.y && y < faint.y + faint.down)
                data.set([...(x + k) % 2 ? [255, 0, 0] : [0, 130, 0], x % 2 ? faint.alpha : 255], at);
            else data.set(x < clear ? [0, 0, 0, 0] : x >= 3 * k && x < 3 * k + square && y < square ? [200, 40, 40, 255] : still && some(3) ? still.subarray(at, at + 4) : [light, light, light + 8 * (y & 1), 255], at);
        }
        frames.push({ x: 0, y: 0, w, h, pixels: data, delay: some(300), unit: 100, gone: 0, blend: 0 });
    }
    return { w, h, frames, plays: some(4), shared: false, orientation: 1 };
}

// Noise in which a square in a corner changes, and a few pixels at the edges and corners of the canvas or of the last change. Code that
// leaves out what stays the same can forget these, and noise takes so many bytes that most frames have losses. Some frames begin with
// the picture before the last one, for code that compares with a wrong one.
export function edges({ some, one }, few) {
    const w = 36 + some(28), h = 36 + some(28), clear = few || some(3) ? 0 : some(12), color = () => few ? 80 + 6 * some(6) : 80 + some(90), noise = () => [color(), color(), color(), 255], frames = [];
    let last = { x: some(w), y: some(h), a: 8, b: 8 };
    for (let k = 0; k < 4; k++) {
        const data = k ? Buffer.from(frames[k > 1 && some(2) ? k - 2 : k - 1].pixels) : Buffer.concat(many(w * h, i => Buffer.from(i % w < clear ? [0, 0, 0, 0] : noise())));
        const fill = ({ x, y, a, b }, pixel) => { for (let j = y; j < y + b; j++) for (let i = x; i < x + a; i++) data.set(pixel(), 4 * (j * w + i)); };
        const put = (x, y, a, b) => ({ x: Math.max(0, Math.min(x, w - 1)), y: Math.max(0, Math.min(y, h - 1)), a, b });
        const inside = r => ({ ...r, a: Math.min(r.a, w - r.x), b: Math.min(r.b, h - r.y) });
        if (k) {
            const spots = many(1 + some(3), () => inside(put(one([0, 1, w - 1, w - 1, w - 2, last.x - 1, last.x, last.x + last.a - 1, last.x + last.a]),
                one([0, 1, h - 1, h - 1, h - 2, last.y - 1, last.y, last.y + last.b - 1, last.y + last.b]), one([1, 1, 2, 3, w]), one([1, 1, 2, 3, h]))));
            const square = inside(put(one([0, w - 24]), one([0, h - 24]), 8 + some(20), 8 + some(20)));
            fill(square, noise);
            for (const spot of spots) {
                const pixel = !few && !some(6) ? [0, 0, 0, 0] : k % 2 ? [255, 255, 255, 255] : [0, 0, 0, 255];
                fill(spot, () => pixel);
            }
            last = one([square, ...spots]);
        }
        frames.push({ x: 0, y: 0, w, h, pixels: data, delay: 1, unit: 10, gone: 0, blend: 0 });
    }
    return { w, h, frames, plays: 0, shared: false, orientation: 1 };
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

// The frames of a WebP file: their places, whether they belong to an animation and have losses, and a file for each one alone
export function webpFrames(file, w, h) {
    const frames = [];
    let place = [0, 0, w, h], moving = false, alpha;
    for (let at = 12, size; at < file.length; at += 8 + size + (size & 1)) {
        const name = file.toString("latin1", at, at + 4), data = file.subarray(at + 8, at + 8 + file.readUInt32LE(at + 4));
        size = data.length;
        if (name === "ANMF") {
            const [x, y, across, down] = [0, 3, 6, 9].map(i => data.readUIntLE(i, 3));
            place = [2 * x, 2 * y, across + 1, down + 1];
            moving = true;
            size = 16;             // the picture inside comes next
        }
        if (name === "ALPH") alpha = data;
        if (name !== "VP8 " && name !== "VP8L") continue;
        const parts = alpha ? [header(16, place[2], place[3]), riff("ALPH", alpha)] : [];
        frames.push({ place, moving, lossy: name === "VP8 ", file: container(...parts, riff(name, data)) });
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

/* ---- JPEG ---- */

// The places of the levels of a square, from long to short waves
const zigzag = Array.from({ length: 64 }, (_, i) => i).sort((a, b) => {
    const [[x, y, d], [u, v, e]] = [a, b].map(i => [i & 7, i >> 3, (i & 7) + (i >> 3)]);
    return d - e || (d & 1 ? y - v : x - u);
});
const waves = Array.from({ length: 8 }, (_, u) => Array.from({ length: 8 }, (_, x) => Math.cos((2 * x + 1) * u * Math.PI / 16) / (u ? 2 : Math.sqrt(8))));
// The kinds of first levels have codes with 5 bits, and runs of zeros with a level have 8.
const kinds = [Array.from({ length: 16 }, (_, i) => i), Array.from({ length: 240 }, (_, i) => (i / 15 << 4) + i % 15)];
const codes = kinds.map((list, i) => Buffer.from([16 * i, ...Array.from({ length: 16 }, (_, n) => n === [4, 7][i] ? list.length : 0), ...list]));

// Other programs seldom write such files: each component has its own sampling factors, and samples have
// 8 or 12 bits. All steps are the same. `scans` is "one", "each" for a scan for each component,
// "progressive", or "many" for one with each level of each component.
export function jpegFile({ w, h, frames: [{ pixels }], orientation = 1 }, { bits, factors, step, scans, every }) {
    const segment = (marker, ...bytes) => Buffer.from([255, marker, bytes.length + 2 >> 8, bytes.length + 2 & 255, ...bytes]);
    const progressive = scans === "progressive" || scans === "many", [across, down] = [0, 1].map(i => Math.max(...factors.map(f => f[i])));
    const wide = Math.ceil(w / 8 / across), high = Math.ceil(h / 8 / down), scale = (2 ** bits - 1) / 255;
    // The last one is black ink.
    const value = [([r, g, b]) => 0.299 * r + 0.587 * g + 0.114 * b, ([r, g, b]) => 128 - 0.1687 * r - 0.3313 * g + 0.5 * b,
        ([r, g, b]) => 128 + 0.5 * r - 0.4187 * g - 0.0813 * b, ([r, g]) => 255 - (r + g) / 4];
    const components = factors.map(([x, y], i) => {
        const columns = wide * x, sample = (u, v) => {
            const at = 4 * (w * Math.min(h - 1, v * down / y | 0) + Math.min(w - 1, u * across / x | 0));
            return (Math.min(255, value[i](pixels.subarray(at, at + 4))) - 128) * scale;
        };
        const square = n => {
            const [left, top] = [8 * (n % columns), 8 * Math.floor(n / columns)];
            const rows = Array.from({ length: 8 }, (_, v) => Array.from({ length: 8 }, (_, u) => sample(left + u, top + v)));
            const half = rows.map(row => waves.map(wave => wave.reduce((sum, c, k) => sum + c * row[k], 0)));
            return zigzag.map(k => Math.round(waves[k >> 3].reduce((sum, c, y) => sum + c * half[y][k & 7], 0) / step));
        };
        return { x, y, columns, squares: Array.from({ length: columns * high * y }, (_, n) => square(n)),
            own: [Math.ceil(Math.ceil(w * x / across) / 8), Math.ceil(Math.ceil(h * y / down) / 8)] };
    });

    function scan(list, first, last) {
        const bytes = [], before = list.map(() => 0);
        let text = "";
        const level = (kind, zeros, value) => {
            const size = 32 - Math.clz32(Math.abs(value)), code = kind ? 15 * zeros + size : size;
            text += code.toString(2).padStart(kind ? 8 : 5, "0") + (size ? (value < 0 ? value + 2 ** size - 1 : value).toString(2).padStart(size, "0") : "");
        };
        const flush = () => {
            for (const part of text.match(/.{1,8}/g) ?? []) {
                bytes.push(parseInt(part.padEnd(8, "1"), 2));
                if (bytes.at(-1) === 255) bytes.push(0);
            }
            text = "";
        };
        const write = (k, column, row) => {
            const { columns, squares } = components[list[k]], levels = squares[columns * row + column];
            if (first === 0) {
                level(0, 0, levels[0] - before[k]);
                before[k] = levels[0];
            }
            let zeros = 0;
            for (let i = Math.max(1, first); i <= last; i++) {
                if (!levels[i]) { zeros++; continue; }
                for (; zeros > 15; zeros -= 16) level(1, 15, 0);
                level(1, zeros, levels[i]);
                zeros = 0;
            }
            if (zeros) level(1, 0, 0);
        };
        const alone = list.length === 1, [x, y] = alone ? components[list[0]].own : [wide, high];
        for (let n = 0; n < x * y; n++) {
            if (every && n && n % every === 0) {
                flush();
                bytes.push(255, 0xd0 + (n / every - 1) % 8);
                before.fill(0);
            }
            const [column, row] = [n % x, Math.floor(n / x)];
            if (alone) write(0, column, row);
            else list.forEach((i, k) => {
                const c = components[i];
                for (let j = 0; j < c.x * c.y; j++) write(k, column * c.x + j % c.x, row * c.y + Math.floor(j / c.x));
            });
        }
        flush();
        return Buffer.concat([segment(0xda, list.length, ...list.flatMap(i => [i + 1, 0]), first, last, 0), Buffer.from(bytes)]);
    }

    const all = factors.map((_, i) => i);
    const data = scans === "one" ? [scan(all, 0, 63)] : scans === "each" ? all.map(i => scan([i], 0, 63))
        : [scan(all, 0, 0), ...all.flatMap(i => scans === "many" ? Array.from({ length: 63 }, (_, k) => scan([i], k + 1, k + 1)) : [scan([i], 1, 5), scan([i], 6, 63)])];
    return Buffer.concat([
        Buffer.from([255, 0xd8]), segment(0xe1, ...Buffer.from(`457869660000${"4d4d002a0000000800010112000300000001000"}${orientation}000000000000`, "hex")),
        segment(0xdb, 0, ...Array(64).fill(step)), segment(progressive ? 0xc2 : 0xc1, bits, h >> 8, h & 255, w >> 8, w & 255, factors.length,
            ...factors.flatMap(([x, y], i) => [i + 1, x << 4 | y, 0])),
        ...codes.map(table => segment(0xc4, ...table)), segment(0xdd, every >> 8, every & 255), ...data, Buffer.from([255, 0xd9]),
    ]);
}

/** How many milliseconds each frame of a GIF, PNG or WebP file stays. A PNG file can have fractions of them. */
export function timesOf(file) {
    const times = [];
    if (file[0] === 0x47) {
        const table = at => file[at] & 128 ? 6 << (file[at] & 7) : 0, blocks = at => { while (file[at]) at += 1 + file[at]; return at + 1; };
        let delay = 0;
        for (let at = 13 + table(10); file[at] === 0x21 || file[at] === 0x2c;)
            if (file[at] === 0x21) {
                if (file[at + 1] === 0xf9) delay = file.readUInt16LE(at + 4);
                at = blocks(at + 2);
            } else {
                times.push(10 * delay);
                delay = 0;
                at = blocks(at + 11 + table(at + 9));
            }
    } else if (file[0] === 0x52) {
        for (let at = 12; at < file.length; at += 8 + file.readUInt32LE(at + 4) + 1 & ~1) if (file.toString("latin1", at, at + 4) === "ANMF") times.push(file.readUIntLE(at + 20, 3));
    } else for (let at = 8; at < file.length; at += 12 + file.readUInt32BE(at)) if (file.toString("latin1", at + 4, at + 8) === "fcTL") times.push(1000 * file.readUInt16BE(at + 28) / (file.readUInt16BE(at + 30) || 100));
    return times;
}

/** Our results show a picture longer if the next frames of the source are the same and all of these times are longer than 10 ms. This is what such a
 * result shows in each frame of the source. The last one of them gets what is left of the time, so a wrong one stays wrong. */
export function forEachFrame(found, times) {
    if (!found?.screens || found.screens.length >= times.length) return found;
    const screens = [], own = [];
    for (const [i, screen] of found.screens.entries())
        for (let time = found.times[i], more = true; more; ) {
            const next = times[own.length];
            // A time can be rounded.
            more = next > 10 && time - next > 9;
            screens.push(screen);
            own.push(more ? next : time);
            time -= next;
        }
    return { ...found, screens, times: own, frames: found.frames === found.screens.length ? screens.length : found.frames };
}

/** The same with the screens only: spread() in native/proofs/Spec/Results.lean. Nothing if the times don't fit. */
export function during(screens, own, times) {
    if (times.length < 2) return screens;
    const found = forEachFrame({ screens, times: own }, times);
    return found.times.length === times.length && found.times.every((time, i) => Math.abs(time - times[i]) <= 1) ? found.screens : [];
}
