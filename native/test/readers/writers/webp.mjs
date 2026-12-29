// A writer for lossless pictures and containers of WebP. It takes random decisions, so its files use everything that the
// format allows, also what no encoder writes. The numbers of sections are those of RFC 9649.
import { riff as chunk } from "../../../../test/inputs.mjs";
import { chanceFor, many } from "../sources.mjs";

export const random = chanceFor(9649);
const { some, one, between, often } = random;

// How often the files have each feature
export const used = new Map();
export const use = (feature, times = 1) => used.set(feature, (used.get(feature) ?? 0) + Number(times));

/* ---- Bits and prefix codes ---- */

// A stream of bits. The lowest bit of a number comes first.
export class Bits {
    bits = [];
    put(value, count) {
        for (let i = 0; i < count; i++) this.bits.push(value >>> i & 1);
    }
    bytes() {
        const bytes = Buffer.alloc(this.bits.length + 7 >> 3);
        this.bits.forEach((bit, i) => { bytes[i >> 3] |= bit << (i & 7); });
        return bytes;
    }
}

// A prefix code, from the lengths of its codes: pairs of a symbol and its length. A single symbol takes no bits.
export class Code {
    constructor(lengths) {
        this.lengths = new Map(lengths);
        this.symbols = [...this.lengths.keys()].sort((a, b) => a - b);
        this.codes = new Map();
        let next = 0, last = 0;
        for (const [symbol, length] of [...this.lengths].sort((a, b) => a[1] - b[1] || a[0] - b[0])) {
            const code = next << length - last;
            // The highest bit of a code comes first.
            this.codes.set(symbol, this.symbols.length > 1 ? many(length, i => code >> length - 1 - i & 1) : []);
            [next, last] = [code + 1, length];
        }
    }

    // A complete code for these symbols
    static random(symbols, most = 15) {
        const lengths = [symbols.length > 1 ? 0 : 1];
        while (lengths.length < symbols.length) {
            const i = some(lengths.length);
            if (lengths[i] < most) lengths.push(++lengths[i]);
        }
        return new Code(symbols.map(symbol => [symbol, lengths.splice(some(lengths.length), 1)[0]]));
    }

    put(bits, symbol) {
        bits.bits.push(...this.codes.get(symbol));
    }

    // Write the lengths of all codes of an alphabet, in one of many possible ways.
    write(bits, size) {
        if (this.symbols.at(-1) < 256 && [...this.lengths.values()].every(length => length === 1) && often(50))
            return writeSimple(bits, this.symbols);
        const numbers = shorten(many(size, symbol => this.lengths.get(symbol) ?? 0)), all = numbers.length;
        let most;
        if (often(50)) {
            // Zeros at the end aren't needed if the file says how many numbers there are.
            while (numbers.length > 2 && [0, 17, 18].includes(numbers.at(-1)[0])) numbers.pop();
            most = numbers.length < all ? numbers.length : between(all, size);
        }
        const others = sample(many(19, i => i), one([0, 0, 1, 3]));
        writeLengths(bits, numbers, most, Code.random([...new Set([...numbers.map(([number]) => number), ...others])], 7));
    }
}

// Some members of a list, in the same order
function sample(list, count) {
    const left = [...list];
    while (left.length > count) left.splice(some(left.length), 1);
    return left;
}

function writeSimple(bits, symbols) {
    const wide = symbols[0] > 1 || often(30);
    bits.put(1, 1);
    bits.put(symbols.length - 1, 1);
    bits.put(wide, 1);
    symbols.forEach((symbol, i) => bits.put(symbol, i || wide ? 8 : 1));
}

// Numbers for these lengths, each with its extra bits and their count: 16 repeats the last length that isn't 0, and 17
// and 18 are several zeros.
function shorten(lengths) {
    const numbers = [];
    let last = 8;
    for (let at = 0, same; at < lengths.length; at += same) {
        const length = lengths[at];
        for (same = 1; lengths[at + same] === length;) same++;
        for (let left = same; left;) {
            const choices = [[length, 0, 0, 1]];
            for (const [number, least, more, repeated] of [[17, 3, 3, 0], [18, 11, 7, 0], [16, 3, 2, last]])
                if (length === repeated && left >= least) {
                    const count = between(least, Math.min(left, least + 2 ** more - 1));
                    choices.push([number, count - least, more, count]);
                }
            const [number, extra, more, count] = often(80) ? choices.at(-1) : one(choices);
            numbers.push([number, extra, more]);
            last = length || last;
            left -= count;
        }
    }
    return numbers;
}

const order = [17, 18, 0, 1, 2, 3, 4, 5, 16, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];

// A normal prefix code. `most` is max_symbol, if there is one, and `code` is the one for the numbers.
function writeLengths(bits, numbers, most, code) {
    const count = between(Math.max(4, ...code.symbols.map(symbol => order.indexOf(symbol) + 1)), 19);
    bits.put(0, 1);
    bits.put(count - 4, 4);
    for (const symbol of order.slice(0, count)) bits.put(code.lengths.get(symbol) ?? 0, 3);
    bits.put(most !== undefined, 1);
    if (most !== undefined) {
        const size = between(many(8, k => k).find(k => most - 2 < 4 << 2 * k), 7);
        bits.put(size, 3);
        bits.put(most - 2, 2 + 2 * size);
    }
    for (const [number, extra, more] of numbers) {
        code.put(bits, number);
        bits.put(extra, more);
    }
}

/* ---- 3.6.2: Lengths and distances ---- */

// The smallest value of a prefix code for lengths and distances, and the number of its extra bits
export function smallest(prefix) {
    if (prefix < 4) return [prefix + 1, 0];
    const more = prefix - 2 >> 1;
    return [(2 + prefix % 2 << more) + 1, more];
}

// The prefix code of a length or a distance, and the extra bits with their count
export function split(value) {
    const prefix = many(40, p => p).findLast(p => smallest(p)[0] <= value), [least, more] = smallest(prefix);
    return [prefix, value - least, more];
}

// The closest pixel is the first one. Equally close ones are in the order of their columns, first left and then right.
const near = many(128, i => [i % 16 - 7, i >> 4]).filter(([x, y]) => y || x > 0)
    .sort(([a, b], [c, d]) => a * a + b * b - c * c - d * d || Math.abs(a) - Math.abs(c) || (a < 0) - (c < 0));

// How many pixels back a copy begins, in a picture with w columns
export function distance(code, w) {
    if (code > 120) return code - 120;
    const [x, y] = near[code - 1];
    return Math.max(1, x + y * w);
}

/* ---- 3.7.2.3: Pixels ---- */

export const emptyCache = "a color from a place of the cache that nobody has written";
export const bundled = "a predictor above bundled pixels that looks to the upper right";

// The pixels of an image so far, as numbers of 32 bits, and its color cache
class Pixels {
    done = [];
    constructor(w, h, bits) {
        [this.w, this.h, this.bits, this.cache] = [w, h, bits, Array(bits && 1 << bits).fill(0)];
    }
    get left() {
        return this.w * this.h - this.done.length;
    }
    add(pixel) {
        this.done.push(pixel);
        if (this.bits) this.cache[Math.imul(0x1e35a7bd, pixel) >>> 32 - this.bits] = pixel;
    }
}

// Write a copy of earlier pixels, if we find one that stays inside of the picture.
function writeCopy(bits, group, pixels) {
    const lengths = group[0].symbols.filter(symbol => symbol >= 256 && symbol < 280 && smallest(symbol - 256)[0] <= pixels.left);
    if (!lengths.length) return false;
    const symbol = one(lengths), [least, more] = smallest(symbol - 256), length = between(least, Math.min(least + 2 ** more - 1, pixels.left));
    for (let tries = 0; tries < 4; tries++) {
        const prefix = one(group[4].symbols), [first, further] = smallest(prefix), code = first + some(2 ** further), far = distance(code, pixels.w);
        if (far > pixels.done.length) continue;
        group[0].put(bits, symbol);
        bits.put(length - least, more);
        group[4].put(bits, prefix);
        bits.put(code - first, further);
        use(`copy from ${code <= 120 ? "nearby" : "far away"}`);
        use("overlapping copy", far < length);
        for (let i = 0; i < length; i++) pixels.add(pixels.done.at(-far));
        return true;
    }
    return false;
}

// Write a copy, a color from the cache, or a pixel.
function writeNext(bits, group, pixels) {
    const kind = some(100);
    if (kind < 30 && writeCopy(bits, group, pixels)) return;
    const places = group[0].symbols.filter(symbol => symbol >= 280);
    if (kind < 60 && places.length) {
        const place = one(places) - 280;
        group[0].put(bits, 280 + place);
        use("color from the cache");
        use(emptyCache, place > 0 && pixels.cache[place] === 0 && pixels.cache[0] !== 0);
        pixels.add(pixels.cache[place]);
        return;
    }
    const color = [one(group[0].symbols.filter(symbol => symbol < 256)), ...group.slice(1, 4).map(code => one(code.symbols))], [green, red, blue, alpha] = color;
    color.forEach((symbol, i) => group[i].put(bits, symbol));
    pixels.add((alpha << 24 | red << 16 | green << 8 | blue) >>> 0);
}

/* ---- 3.8.3: Images ---- */

// How many blocks with a side of 2^bits pixels cover n pixels
const blocks = (n, bits) => n + (1 << bits) - 1 >> bits;
const from = (first, end) => many(end - first, i => first + i);
const few = symbols => sample(symbols, one([1, 1, 2, 3, 10, 40, 256]));

// Codes for green with lengths and the cache, for red, blue, alpha, and distances. A group that nobody needs is short.
function writeGroup(bits, cache, needed, { green, red, others }) {
    const symbols = [[...few(green), ...few(from(256, 280)), ...few(from(280, 280 + cache))], few(red), few(others), few(others), few(from(0, 40))];
    return [280 + cache, 256, 256, 256, 40].map((size, i) => {
        const code = needed ? Code.random(symbols[i]) : new Code([[some(40), 1]]);
        code.write(bits, size);
        return code;
    });
}

// An image with random pixels of these components. The main one can have different codes for its parts. The result has the
// pixels as numbers of 32 bits.
function writeImage(bits, w, h, { main = false, green = from(0, 256), red = from(0, 256), others = from(0, 256) } = {}) {
    const cache = one([0, 0, between(1, 11)]);
    bits.put(cache > 0, 1);
    if (cache) {
        bits.put(cache, 4);
        use(`cache of ${cache} bits`);
    }
    const pixels = new Pixels(w, h, cache), several = main && often(50);
    let block = 14, numbers = [0];          // a single block, which has the group 0
    if (main) bits.put(several, 1);
    if (several) {
        block = between(2, 9);
        bits.put(block - 2, 3);
        // Red is the higher part of the number of a group.
        numbers = writeImage(bits, blocks(w, block), blocks(h, block), { green: from(0, one([1, 2, 5, 30])), red: often(90) ? [0] : [0, 1] }).map(pixel => pixel >>> 8 & 0xffff);
        use("several groups");
    }
    const groups = many(Math.max(...numbers) + 1, n => writeGroup(bits, pixels.cache.length, numbers.includes(n), { green, red, others }));
    while (pixels.left) {
        const x = pixels.done.length % w, y = Math.floor(pixels.done.length / w);
        writeNext(bits, groups[numbers[(y >> block) * blocks(w, block) + (x >> block)]], pixels);
    }
    return pixels.done;
}

// An image-stream with random transforms. A flat one is like alpha: only its green component matters.
export function writeStream(bits, w, h, flat = false) {
    const kinds = flat ? one([[], [3]]) : many(one([0, 1, 1, 2, 3, 4]), () => 0).reduce(all => [...all, one([0, 1, 2, 3].filter(kind => !all.includes(kind)))], []);
    const components = flat ? { red: [0], others: [0] } : {}, whole = w;
    for (const kind of kinds) {
        bits.put(1, 1);
        bits.put(kind, 2);
        if (kind < 2) {
            const block = between(2, 9);
            bits.put(block - 2, 3);
            const image = writeImage(bits, blocks(w, block), blocks(h, block), kind ? {} : { green: from(0, 14) });
            if (!kind) {
                const modes = new Set(image.map(pixel => pixel >>> 8 & 255));
                modes.forEach(mode => use(`mode ${mode}`));
                use(bundled, w < whole && [3, 5, 9, 10].some(mode => modes.has(mode)));
            }
        }
        if (kind === 3) {
            const colors = one([1, 2, 3, 4, 5, 16, 17, 256, between(1, 256)]);
            bits.put(colors - 1, 8);
            writeImage(bits, colors, 1, components);
            w = blocks(w, colors <= 2 ? 3 : colors <= 4 ? 2 : colors <= 16 ? 1 : 0);
        }
        use(`transform ${kind}`);
    }
    bits.put(0, 1);
    writeImage(bits, w, h, { main: true, ...components });
}

/* ---- 3.4: Pictures ---- */

function start(w, h, hint = 1) {
    const bits = new Bits();
    bits.put(0x2f, 8);
    bits.put(w - 1, 14);
    bits.put(h - 1, 14);
    bits.put(hint, 1);
    bits.put(0, 3);
    return bits;
}

// The data of a VP8L chunk
export function randomPicture(w, h) {
    const bits = start(w, h);
    writeStream(bits, w, h);
    return bits.bytes();
}

// The data of a VP8L chunk with these pixels. All codes have 8 bits, and are the numbers themselves.
export function plain({ w, h, pixels }, hint = 1) {
    const bits = start(w, h, hint);
    bits.put(0, 3);
    for (const size of [280, 256, 256, 256]) writeLengths(bits, many(size, i => [i < 256 ? 8 : 0, 0, 0]), undefined, new Code([[0, 1], [8, 1]]));
    writeSimple(bits, [0]);
    for (let i = 0; i < pixels.length; i += 4)
        for (const j of [1, 0, 2, 3])
            for (let bit = 7; bit >= 0; bit--) bits.bits.push(pixels[i + j] >> bit & 1);
    return bits.bytes();
}

// The start of a picture without transforms, up to these five codes. The rest has to follow.
export function withCodes(w, h, ...codes) {
    const bits = start(w, h);
    bits.put(0, 3);
    codes.forEach((code, i) => code.write(bits, [280, 256, 256, 256, 40][i]));
    return bits;
}

// A file with a picture whose data are these numbers, each with its count of bits
export function withBits(w, h, ...numbers) {
    const bits = start(w, h);
    for (const [value, count] of numbers) bits.put(value, count);
    return riff(chunk("VP8L", bits.bytes()));
}

// Pictures whose tiles of 4 × 4 pixels have these groups of codes. Each group has a single color, which has its number. `flat`
// is for alpha: only green matters there.
function writeGroups(bits, w, h, groups, flat = false) {
    bits.put(0, 2);          // no transform and no cache
    bits.put(1, 1);
    bits.put(0, 3);
    bits.put(0, 1);
    for (const size of [280, 256]) writeLengths(bits, many(size, i => [i < 256 ? 8 : 0, 0, 0]), undefined, new Code([[0, 1], [8, 1]]));
    for (const symbol of [0, 255, 0]) writeSimple(bits, [symbol]);
    for (const group of groups)
        for (const byte of [group & 255, group >> 8]) for (let bit = 7; bit >= 0; bit--) bits.put(byte >> bit, 1);
    many(Math.max(...groups) + 1, i => [i & 255, flat ? 0 : i >> 8, 0, flat ? 0 : 255, 0].forEach(symbol => writeSimple(bits, [symbol])));
    return many(w * h, i => groups[(Math.floor(i / w) >> 2) * blocks(w, 2) + (i % w >> 2)]);
}
export function withGroups(w, h, groups) {
    const bits = start(w, h), numbers = writeGroups(bits, w, h, groups);
    return { data: bits.bytes(), picture: { w, h, pixels: Buffer.from(numbers.flatMap(i => [i >> 8, i & 255, 0, 255])) } };
}
export function alphaWithGroups(w, h, groups) {
    const bits = new Bits();
    writeGroups(bits, w, h, groups, true);
    return bits.bytes();
}

// A simple code for one or two symbols, as such numbers
export const only = (...symbols) => [[1, 1], [symbols.length - 1, 1], [1, 1], ...symbols.map(symbol => [symbol, 8])];

// A normal code, as such numbers. The codes for its lengths have 4 bits. The numbers 16 to 18 have none.
export function normal(lengths, most) {
    const bits = new Bits();
    writeLengths(bits, lengths.map(length => [length, 0, 0]), most, new Code(many(16, i => [i, 4])));
    return bits.bits.map(bit => [bit, 1]);
}

/* ---- 2: The container ---- */

export { chunk };
export const flags = { animation: 2, xmp: 4, exif: 8, alpha: 16, icc: 32 };          // of VP8X

export const riff = (...chunks) => chunk("RIFF", Buffer.concat([Buffer.from("WEBP"), ...chunks]));

// The names and payloads of chunks
export function chunks(data) {
    const found = [];
    for (let at = 0; at + 8 <= data.length;) {
        const size = data.readUInt32LE(at + 4);
        found.push([data.toString("latin1", at, at + 4), data.subarray(at + 8, at + 8 + size)]);
        at += 8 + size + size % 2;
    }
    return found;
}

const u24 = (...values) => Buffer.from(values.flatMap(n => [n & 255, n >> 8 & 255, n >> 16]));
export const vp8x = (flags, w, h, more = "") => chunk("VP8X", Buffer.concat([Buffer.of(flags, 0, 0, 0), u24(w - 1, h - 1), Buffer.from(more)]));
export const anim = (plays = 0, more = "") => chunk("ANIM", Buffer.concat([Buffer.of(16, 32, 48, 64, plays & 255, plays >> 8), Buffer.from(more)]));
export const anmf = ([x, y, w, h], time, flags, ...content) => chunk("ANMF", Buffer.concat([u24(x / 2, y / 2, w - 1, h - 1, time), Buffer.of(flags), ...content]));

export function exif(orientation, { mark = "", big = false } = {}) {
    const numbers = [[42, 2], [8, 4], [1, 2], [274, 2], [3, 2], [1, 4], [orientation, 2], [0, 6]].map(([value, size]) => {
        const bytes = Buffer.alloc(size);
        bytes[big ? size - 1 : 0] = value & 255;
        bytes[big ? size - 2 : 1] = value >> 8;
        return bytes;
    });
    return chunk("EXIF", Buffer.concat([Buffer.from(mark + (big ? "MM" : "II")), ...numbers]));
}

// A color profile with a header and the number of tags
export function icc(size, space = "RGB ", tags = 0) {
    const data = random.noise(size);
    data.writeUInt32BE(size);
    data[8] = 2;
    data.write(space, 16);
    data.write("acsp", 36);
    data.writeUInt32BE(tags, 128);
    return chunk("ICCP", data);
}
