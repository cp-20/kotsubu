// Random animations, and what their screens show
import { inflateSync } from "node:zlib";

export const random = seed => {
    // The first numbers must not be similar for similar seeds.
    seed = Math.imul(seed ^ 0x5bd1e995, 0x9e3779b1);
    return n => Math.floor((seed = Math.imul(1664525, seed) + 1013904223 >>> 0) * n / 2 ** 32);
};

const u16 = n => [n & 255, n >> 8];
const order = (h, interlaced) => interlaced ? [[0, 8], [4, 8], [2, 4], [1, 2]].flatMap(([y, step]) =>
    Array.from({ length: Math.ceil(Math.max(0, h - y) / step) }, (_, i) => y + i * step)) : [...Array(h).keys()];

// The data of an image, whose codes all have nine bits: a code for each pixel, and a new start often enough
function codes(indices) {
    const bytes = [];
    let bits = 0, count = 0;
    const put = code => {
        bits |= code << count;
        for (count += 9; count >= 8; count -= 8, bits >>>= 8) bytes.push(bits & 255);
    };
    indices.forEach((index, i) => { if (i % 250 === 0) put(256); put(index); });
    put(257);
    if (count) bytes.push(bits);
    return Array.from({ length: Math.ceil(bytes.length / 255) }, (_, i) => bytes.slice(255 * i, 255 * i + 255)).flatMap(x => [x.length, ...x]);
}

// A GIF file. Each frame has a place, a number for the color of each pixel, and the number of its transparent
// color, or none. gone tells what happens to it: 1 keeps it, 2 clears its place, 3 shows again what was there.
export function gifOf(w, h, colors, frames) {
    const table = list => [...list.flat(), ...Array(768).fill(0)].slice(0, 768);
    return Buffer.from([...Buffer.from("GIF89a"), ...u16(w), ...u16(h), 0xf7, 0, 0, ...table(colors),
        ...frames.flatMap(f => {
            const rows = order(f.h, f.interlaced).flatMap(y => [...f.indices.slice(y * f.w, (y + 1) * f.w)]);
            return [0x21, 0xf9, 4, f.gone << 2 | (f.none !== undefined), ...u16(f.delay), f.none ?? 0, 0,
                0x2c, ...u16(f.x), ...u16(f.y), ...u16(f.w), ...u16(f.h), (f.interlaced ? 0x40 : 0) | (f.colors ? 0x87 : 0),
                ...f.colors ? table(f.colors) : [], 8, ...codes(rows), 0];
        }), 0x3b]);
}

// Comments in a GIF file change its size, but not the result. They take at least five bytes.
export function padded(gif, size) {
    const parts = [gif.subarray(0, -1), [0x21, 0xfe]];
    for (let rest = size - gif.length - 3; rest;) {
        const n = rest === 257 ? 255 : Math.min(rest, 256);
        parts.push([n - 1], new Uint8Array(n - 1));
        rest -= n;
    }
    return Buffer.concat([...parts, [0, 0x3b]].map(part => Buffer.from(part)));
}

// The pixels of each screen, as RGBA
export function gifScreens(w, h, colors, frames) {
    let screen = Buffer.alloc(4 * w * h);
    return frames.map(f => {
        const before = Buffer.from(screen);
        f.indices.forEach((index, i) => {
            if (index !== f.none) screen.set([...(f.colors ?? colors)[index], 255], 4 * ((f.y + Math.floor(i / f.w)) * w + f.x + i % f.w));
        });
        const shown = Buffer.from(screen);
        if (f.gone === 2) for (let y = f.y; y < f.y + f.h; y++) screen.fill(0, 4 * (y * w + f.x), 4 * (y * w + f.x + f.w));
        if (f.gone === 3) screen = before;
        return shown;
    });
}

const paeth = (a, b, c) => {
    const p = a + b - c, [x, y, z] = [a, b, c].map(v => Math.abs(p - v));
    return x <= y && x <= z ? a : y <= z ? b : c;
};
function unfilter(data, w, h, samples) {
    const line = w * samples, out = Buffer.alloc(line * h);
    for (let y = 0; y < h; y++)
        for (let i = 0; i < line; i++) {
            const a = i < samples ? 0 : out[y * line + i - samples], b = y ? out[(y - 1) * line + i] : 0;
            const c = y && i >= samples ? out[(y - 1) * line + i - samples] : 0;
            const guess = [0, a, b, a + b >> 1, paeth(a, b, c)][data[y * (line + 1)]];
            out[y * line + i] = data[y * (line + 1) + 1 + i] + guess;
        }
    return out;
}

// The screens of a result while the frames of its source are shown, which take so many milliseconds. If nothing changes, a frame can stay for
// several of them, but not for one of up to 10 ms.
function atTimes(screens, own, times, all = []) {
    for (const [k, screen] of screens.entries())
        for (let time = own[k], more = true; more; time -= times[all.length - 1]) {
            const next = times[all.length];
            all.push(screen);
            more = next > 10 && time - next > 10;
            // AVIF files have no frame of 0 ms.
            if (!more && !(Math.abs(time - next) <= (next ? 0 : 1))) throw Error(`frame ${k} takes ${own[k]} ms, but frame ${all.length - 1} of the source should end with it`);
        }
    if (all.length !== times.length) throw Error(`${all.length} frames instead of ${times.length}`);
    return all;
}

// The pixels of each screen of a PNG file from this package, as RGBA, or of the screens at these times
export function pngScreens(file, times) {
    file = Buffer.from(file);
    const w = file.readUInt32BE(16), h = file.readUInt32BE(20), type = file[25], samples = [1, 0, 3, 1, 2, 0, 4][type], frames = [];
    let palette, alpha = [], place = { x: 0, y: 0, w, h };
    for (let at = 8; at < file.length; at += 12 + file.readUInt32BE(at)) {
        const name = file.toString("latin1", at + 4, at + 8), data = file.subarray(at + 8, at + 8 + file.readUInt32BE(at));
        if (name === "PLTE") palette = data;
        if (name === "tRNS") alpha = data;
        if (name === "fcTL") {
            const [fw, fh, x, y] = [4, 8, 12, 16].map(i => data.readUInt32BE(i));
            place = { x, y, w: fw, h: fh, gone: data[24], blend: data[25], time: 1000 * data.readUInt16BE(20) / data.readUInt16BE(22) };
        }
        if (name === "IDAT" || name === "fdAT") {
            if (!place.data) frames.push(Object.assign(place, { data: [] }));
            place.data.push(name === "IDAT" ? data : data.subarray(4));
        }
    }
    const depth = file[24], screen = Buffer.alloc(4 * w * h);
    const screens = frames.map(f => {
        const all = inflateSync(Buffer.concat(f.data)), before = Buffer.from(screen), line = Math.ceil(f.w * samples * depth / 8);
        const raw = depth === 8 ? unfilter(all, f.w, f.h, samples) : unfilter(all, line, f.h, 1);
        for (let y = 0; y < f.h; y++)
            for (let x = 0; x < f.w; x++) {
                const at = 4 * ((f.y + y) * w + f.x + x), i = depth === 8 ? (y * f.w + x) * samples : 0;
                let color;
                if (type === 3) {
                    const index = depth === 8 ? raw[i] : raw[y * line + (x * depth >> 3)] >> 8 - depth - (x * depth & 7) & (1 << depth) - 1;
                    color = [...palette.subarray(3 * index, 3 * index + 3), alpha[index] ?? 255];
                }
                else {
                    if (depth !== 8) throw Error("a depth without a use");
                    color = [[raw[i], raw[i], raw[i], 255], , [raw[i], raw[i + 1], raw[i + 2], 255], , [raw[i], raw[i], raw[i], raw[i + 1]], ,
                        [raw[i], raw[i + 1], raw[i + 2], raw[i + 3]]][type];
                }
                if (f.blend && color[3] === 0) continue;
                if (f.blend && color[3] < 255 && screen[at + 3]) throw Error("a blend that needs a mix");
                screen.set(color, at);
            }
        const shown = Buffer.from(screen);
        if (f.gone === 1) for (let y = f.y; y < f.y + f.h; y++) screen.fill(0, 4 * (y * w + f.x), 4 * (y * w + f.x + f.w));
        if (f.gone === 2) before.copy(screen);
        return shown;
    });
    return times ? atTimes(screens, frames.map(f => f.time), times) : screens;
}

// A random animation in which some parts stay the same: its size, colors and frames
export function randomGif(some, { opaque = some(3), most = 90 } = {}) {
    const w = 1 + some(most), h = 1 + some(most), count = 2 + some(6);
    const length = 2 + some(30), palette = () => Array.from({ length }, () => [some(256), some(256), some(256)]);
    // Most files have one palette for all frames.
    const colors = palette(), own = some(4) ? 0 : 1 + some(3), interlaced = !some(3), frames = [];
    // 0: transparent pixels, 1: none at all, 2: they keep those of an opaque screen
    const shared = () => ({ none: opaque === 1 || (opaque && !frames.length) ? undefined : 0, interlaced,
        colors: own && !some(own) ? palette() : undefined });
    const now = new Uint8Array(w * h);
    while (frames.length < count) {
        const gone = opaque && some(20) ? 1 + 2 * !some(8) : 1 + some(3), delay = some(30);
        if (frames.length && some(2)) {
            // The whole screen again, but with some small changes
            const indices = opaque === 1 ? Uint8Array.from(now) : new Uint8Array(w * h);
            for (let n = 1 + some(4); n; n--) {
                const x = some(w), y = some(h), right = Math.min(w, x + 1 + some(6)), color = some(colors.length);
                for (let row = y; row < Math.min(h, y + 1 + some(3)); row++) indices.fill(color, row * w + x, row * w + right);
            }
            if (opaque === 1) now.set(indices);
            frames.push({ x: 0, y: 0, w, h, indices, gone, delay, ...shared() });
            continue;
        }
        const first = !frames.length && (opaque || some(2));
        const small = some(3), x = first ? 0 : some(w), y = first ? 0 : some(h);
        const fw = first ? w : small ? 1 + some(Math.min(w - x, 12)) : 1 + some(w - x), fh = first ? h : small ? 1 + some(Math.min(h - y, 12)) : 1 + some(h - y);
        // Squares of one color, or with some other pixels in them
        const side = 1 + some(20), noise = [0, 0, 3, 40][some(4)], squares = Array.from({ length: 1 + some(40) }, () => some(colors.length));
        const indices = Uint8Array.from({ length: fw * fh }, (_, i) => noise && !some(noise) ? some(colors.length)
            : squares[((Math.floor((i % fw) / side) * 7 + Math.floor(i / fw / side) * 3)) % squares.length]);
        indices.forEach((index, i) => now[(y + Math.floor(i / fw)) * w + x + i % fw] = index);
        frames.push({ x, y, w: fw, h: fh, indices, gone, delay, ...shared() });
    }
    return { w, h, colors, frames };
}
