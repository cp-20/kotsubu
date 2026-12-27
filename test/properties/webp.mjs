// A strict reader for lossless WebP files, from RFC 9649 and not from our code. It also refuses what readers usually forgive but our own files
// must not have, as in native/proofs/Spec/Strict.lean. The numbers of sections are those of the RFC. Pixels are words with red in the lowest byte.

export const insist = (right, what) => { if (!right) throw new Error(what); };

/* ---- Bits and codes (3.7.2.1) ---- */

class Bits {
    constructor(data) { [this.data, this.at] = [data, 0]; }
    read(n) {
        const { data, at } = this, i = at >> 3;
        this.at += n;
        insist(this.at <= 8 * data.length, "the data ends too early");
        return ((data[i] | data[i + 1] << 8 | data[i + 2] << 16 | data[i + 3] << 24) >>> (at & 7)) & (1 << n) - 1;
    }
}

const lengthOrder = [17, 18, 0, 1, 2, 3, 4, 5, 16, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];

/** The codes with these lengths: how many there are of each length, and the symbols in the order of their codes. A single symbol has no bits. */
function codeOf(lengths) {
    const counts = new Uint16Array(16), starts = new Uint16Array(17), symbols = new Uint16Array(lengths.length);
    let used = 0, last = 0;
    lengths.forEach((n, symbol) => { if (n) counts[n]++, used++, last = symbol; });
    if (used === 1) {
        insist(lengths[last] === 1, "a single symbol has the length 1");
        return { alone: last };
    }
    let room = 1;
    for (let n = 1; n < 16; n++) room = 2 * room - counts[n], starts[n + 1] = starts[n] + counts[n];
    insist(room === 0, "a code is complete");
    lengths.forEach((n, symbol) => { if (n) symbols[starts[n]++] = symbol; });
    return { counts, symbols };
}

function next(bits, { alone, counts, symbols }) {
    if (alone !== undefined) return alone;
    const { data } = bits;
    let { at } = bits, code = 0, first = 0, before = 0;
    for (let n = 1; n < 16; n++) {
        code |= data[at >> 3] >> (at & 7) & 1, at++;
        if (code - first < counts[n]) {
            insist(at <= 8 * data.length, "the data ends inside of a code");
            bits.at = at;
            return symbols[before + code - first];
        }
        before += counts[n], first = first + counts[n] << 1, code <<= 1;
    }
    throw new Error("a code without a meaning");
}

function readCode(bits, size) {
    const lengths = new Uint8Array(size);
    if (bits.read(1)) {
        const two = bits.read(1), first = bits.read(bits.read(1) ? 8 : 1), second = two ? bits.read(8) : first;
        insist(first < size && second < size, "a symbol belongs to its alphabet");
        lengths[first] = lengths[second] = 1;
        return codeOf(lengths);
    }
    const some = new Uint8Array(19), listed = 4 + bits.read(4);
    for (let i = 0; i < listed; i++) some[lengthOrder[i]] = bits.read(3);
    const code = codeOf(some);
    let left = bits.read(1) ? 2 + bits.read(2 + 2 * bits.read(3)) : size, last = 8;
    insist(left <= size, "there aren't more lengths than symbols");
    for (let i = 0; i < size && left; left--) {
        const n = next(bits, code), repeat = n < 16 ? 1 : n === 16 ? 3 + bits.read(2) : n === 17 ? 3 + bits.read(3) : 11 + bits.read(7), length = n < 16 ? n : n === 16 ? last : 0;
        insist(i + repeat <= size, "repeated lengths end inside of the alphabet");
        lengths.fill(length, i, i += repeat);
        if (length) last = length;
    }
    return codeOf(lengths);
}

/* ---- Pixels (3.6.2, 3.7 and 3.8.3). Here, words are 0xaarrggbb. ---- */

// All places near a pixel, the closest first. Among equally close ones, closer columns come first, and then left ones.
const near = Array.from({ length: 128 }, (_, i) => [i % 16 - 7, i >> 4]).filter(([x, y]) => y || x > 0)
    .sort(([a, b], [c, d]) => a * a + b * b - c * c - d * d || Math.abs(a) - Math.abs(c) || (a < 0) - (c < 0));
const tiles = (n, bits) => n + (1 << bits) - 1 >> bits;

function readValue(bits, prefix) {
    if (prefix < 4) return prefix + 1;
    const more = prefix - 2 >> 1;
    return (2 + (prefix & 1) << more) + bits.read(more) + 1;
}

function readImage(bits, w, h, main) {
    const cacheBits = bits.read(1) && bits.read(4), cache = new Uint32Array(cacheBits ? 1 << cacheBits : 0), all = w * h, pixels = new Uint32Array(all);
    insist(cacheBits < 12, "a cache has up to 11 bits");
    let side = 0, map, count = 1;
    if (main && bits.read(1)) {
        side = 2 + bits.read(3);
        map = readImage(bits, tiles(w, side), tiles(h, side)).map(p => p >>> 8 & 0xffff);
        count = map.reduce((a, b) => Math.max(a, b)) + 1;
    }
    const groups = Array.from({ length: count }, () => [280 + cache.length, 256, 256, 256, 40].map(size => readCode(bits, size))), across = tiles(w, side);
    const keep = p => { if (cacheBits) cache[Math.imul(0x1e35a7bd, p) >>> 32 - cacheBits] = p; };
    for (let at = 0; at < all;) {
        const group = groups[map ? map[(Math.floor(at / w) >> side) * across + (at % w >> side)] : 0], s = next(bits, group[0]);
        if (s < 256) {
            const red = next(bits, group[1]), blue = next(bits, group[2]);
            keep(pixels[at++] = (next(bits, group[3]) << 24 | red << 16 | s << 8 | blue) >>> 0);
        } else if (s < 280) {
            const length = readValue(bits, s - 256), code = readValue(bits, next(bits, group[4])), [x, y] = near[code - 1] ?? [];
            const far = code > 120 ? code - 120 : Math.max(1, x + y * w);
            insist(far <= at && at + length <= all, "a copy stays inside of the image");
            for (let end = at + length; at < end; at++) keep(pixels[at] = pixels[at - far]);
        } else keep(pixels[at++] = cache[s - 280]);
    }
    return pixels;
}

/* ---- Transforms (3.5) ---- */

const add = (p, q) => ((p & 0xff00ff00) + (q & 0xff00ff00) & 0xff00ff00 | (p & 0xff00ff) + (q & 0xff00ff) & 0xff00ff) >>> 0;
const each = value => (value(24) << 24 | value(16) << 16 | value(8) << 8 | value(0)) >>> 0, part = (p, i) => p >>> i & 255;
const half = (p, q) => ((p & q) + ((p ^ q) >>> 1 & 0x7f7f7f7f)) >>> 0, clamp = v => v < 0 ? 0 : v > 255 ? 255 : v;
const distance = (p, q) => [0, 8, 16, 24].reduce((sum, i) => sum + Math.abs(part(p, i) - part(q, i)), 0);
const modes = [
    () => 0xff000000, l => l, (l, t) => t, (l, t, tr) => tr, (l, t, tr, tl) => tl, (l, t, tr) => half(half(l, tr), t), (l, t, tr, tl) => half(l, tl), half,
    (l, t, tr, tl) => half(tl, t), (l, t, tr) => half(t, tr), (l, t, tr, tl) => half(half(l, tl), half(t, tr)),
    // The difference of L + T - TL to L is the one of T to TL.
    (l, t, tr, tl) => distance(t, tl) < distance(l, tl) ? l : t, (l, t, tr, tl) => each(i => clamp(part(l, i) + part(t, i) - part(tl, i))),
    (l, t, tr, tl) => { const m = half(l, t); return each(i => clamp(part(m, i) + Math.trunc((part(m, i) - part(tl, i)) / 2))); },
];
const signed = v => v << 24 >> 24;

function readTransform(bits, kind, w, h) {
    if (kind === 2) return [w, p => p.map(v => add(v, (v >>> 8 & 255) * 0x10001))];
    if (kind === 3) {
        const colors = bits.read(8) + 1, table = readImage(bits, colors, 1), few = colors <= 2 ? 3 : colors <= 4 ? 2 : colors <= 16 ? 1 : 0, across = tiles(w, few), size = 8 >> few;
        for (let i = 1; i < colors; i++) table[i] = add(table[i], table[i - 1]);
        return [across, p => Uint32Array.from({ length: w * h }, (_, i) => {
            const x = i % w, index = p[Math.floor(i / w) * across + (x >> few)] >>> 8 + size * (x & (1 << few) - 1) & (1 << size) - 1;
            insist(index < colors, "each index has a color");
            return table[index];
        })];
    }
    const side = 2 + bits.read(3), across = tiles(w, side), image = readImage(bits, across, tiles(h, side)), at = i => image[(Math.floor(i / w) >> side) * across + (i % w >> side)];
    if (kind === 1) return [w, p => p.map((v, i) => {
        const e = at(i), of = (t, c) => signed(t) * signed(c) >> 5, green = v >>> 8, red = (v >>> 16) + of(e, green) & 255;
        return (v & 0xff00ff00 | red << 16 | v + of(e >>> 8, green) + of(e >>> 16, red) & 255) >>> 0;
    })];
    insist(image.every(v => (v >>> 8 & 255) < 14), "there are 14 modes");
    return [w, p => {
        for (let i = 0; i < p.length; i++) {
            const guess = !i ? 0xff000000 : i < w ? p[i - 1] : i % w ? modes[at(i) >>> 8 & 255](p[i - 1], p[i - w], p[i - w + 1], p[i - w - 1]) : p[i - w];
            p[i] = add(p[i], guess);
        }
        return p;
    }];
}

function readStream(bits, w, h) {
    const undo = [], used = new Set();
    let across = w;
    while (bits.read(1)) {
        const kind = bits.read(2);
        insist(!used.has(kind), "each transform comes once");
        used.add(kind);
        const [left, change] = readTransform(bits, kind, across, h);
        undo.unshift(change);
        across = left;
    }
    return undo.reduce((p, change) => change(p), readImage(bits, across, h, true));
}

function ends(bits) {
    const { data, at } = bits;
    insist(data.length === at + 7 >> 3, "nothing follows the last pixel");
    insist(!(at & 7) || !(data[at >> 3] >> (at & 7)), "the unused bits of the last byte are 0");
}

/** The picture in the data of a VP8L chunk: { w, h, pixels } */
export function readLossless(data) {
    const bits = new Bits(data);
    insist(bits.read(8) === 0x2f, "a picture begins with 0x2f");
    const w = bits.read(14) + 1, h = bits.read(14) + 1, alpha = bits.read(1);
    insist(bits.read(3) === 0, "the version is 0");
    const pixels = readStream(bits, w, h);
    ends(bits);
    insist(alpha === Number(pixels.some(p => p < 0xff000000)), "the header says whether there is alpha");
    return { w, h, pixels: pixels.map(p => (p & 0xff00ff00 | p >>> 16 & 255 | (p & 255) << 16) >>> 0) };
}

/** The bytes in the data of an ALPH chunk (2.7.1.2) */
function readAlpha(data, w, h) {
    const kind = data[0] & 3, filter = data[0] >> 2 & 3, rest = data.subarray(1);
    insist(data[0] < 16 && kind < 2, "alpha is as it was, and reserved bits are 0");
    let alpha;
    if (kind) {
        const bits = new Bits(rest);
        alpha = Uint8Array.from(readStream(bits, w, h), p => p >>> 8);
        ends(bits);
    } else {
        insist(rest.length === w * h, "there is one byte for each pixel");
        alpha = Uint8Array.from(rest);
    }
    if (filter) for (let i = 1; i < alpha.length; i++) {
        const left = i % w ? alpha[i - 1] : alpha[i - w], above = i < w ? left : alpha[i - w];
        alpha[i] += filter === 1 || i < w ? left : filter === 2 || !(i % w) ? above : clamp(left + above - alpha[i - w - 1]);
    }
    return alpha;
}

/* ---- Files (2) ---- */

const latin = (data, at) => String.fromCharCode(...data.subarray(at, at + 4)), number = (data, at, n = 4) => { let all = 0; while (n--) all = all * 256 + data[at + n]; return all; };

function chunksOf(data) {
    const all = [];
    for (let at = 0; at < data.length;) {
        const size = number(data, at + 4), end = at + 8 + size;
        insist(end + (size & 1) <= data.length, "a chunk ends inside of the file");
        insist(!(size & 1) || data[end] === 0, "the byte behind an odd size is 0");
        all.push([latin(data, at), data.subarray(at + 8, end)]);
        at = end + (size & 1);
    }
    return all;
}

/** One picture from its chunks: { w, h, pixels } without losses, or { w, h, lossy, alpha } */
function readPicture(chunks) {
    const alpha = chunks[0]?.[0] === "ALPH" ? chunks.shift()[1] : undefined, [[name, data] = []] = chunks;
    insist(chunks.length === 1, "there is one picture, and nothing else");
    if (name === "VP8L") {
        insist(!alpha, "only a lossy picture has a chunk for alpha");
        return readLossless(data);
    }
    insist(name === "VP8 " && !(data[0] & 1) && number(data, 3, 3) === 0x2a019d, "a picture begins with a key frame");
    const [w, h] = [6, 8].map(at => number(data, at, 2));
    insist(w < 1 << 14 && h < 1 << 14, "a picture is shown in its own size");
    return { w, h, lossy: true, data, alpha: alpha && readAlpha(alpha, w, h) };
}

/** A file: { w, h, moving, plays, profile, frames }. A frame has a place, a time, `blend` and `gone`, and what readPicture() gives. */
export function readWebp(file) {
    insist(latin(file, 0) === "RIFF" && latin(file, 8) === "WEBP" && number(file, 4) + 8 === file.length, "a file has its size in front");
    const chunks = chunksOf(file.subarray(12));
    if (chunks[0]?.[0] !== "VP8X") {
        const picture = readPicture(chunks);
        return { w: picture.w, h: picture.h, frames: [{ x: 0, y: 0, ...picture }] };
    }
    const [, head] = chunks.shift(), flags = number(head, 0), w = number(head, 4, 3) + 1, h = number(head, 7, 3) + 1, profile = chunks[0]?.[0] === "ICCP" ? chunks.shift()[1] : undefined;
    insist(head.length === 10 && (flags & ~0x32) === 0 && !!(flags & 32) === !!profile, "the flags say what is there");
    const frames = [], moving = !!(flags & 2);
    let plays;
    if (moving) {
        const [name, data] = chunks.shift() ?? [];
        insist(name === "ANIM" && data.length === 6 && chunks.length, "an animation has its settings and frames");
        insist(number(data, 0) === 0, "the background is transparent");
        plays = number(data, 4, 2);
        for (const [name, data] of chunks) {
            insist(name === "ANMF" && data[15] < 4, "nothing else is between frames");
            const [x, y, across, down, time] = [0, 3, 6, 9, 12].map(at => number(data, at, 3)), picture = readPicture(chunksOf(data.subarray(16)));
            insist(picture.w === across + 1 && picture.h === down + 1 && 2 * x + picture.w <= w && 2 * y + picture.h <= h, "a frame has its size and is inside of the canvas");
            frames.push({ x: 2 * x, y: 2 * y, time, gone: data[15] & 1, blend: !(data[15] & 2), ...picture });
        }
    } else {
        frames.push({ x: 0, y: 0, ...readPicture(chunks) });
        insist(frames[0].w === w && frames[0].h === h, "a picture fills the canvas");
    }
    const clear = frames.some(f => f.lossy ? f.alpha : f.pixels.some(p => p < 0xff000000));
    insist(flags & 16 || !clear, "the flag for alpha is there");
    return { w, h, moving, plays, profile, frames };
}
