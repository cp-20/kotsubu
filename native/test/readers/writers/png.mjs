// Writes zlib streams and PNG files with everything that they can have, and says what their pixels look like.
import { crc32, deflateSync } from "node:zlib";
import { chance, many } from "../sources.mjs";

export const random = chance(Number(process.env.SEED ?? 1) + 47);
const { some, one, noise } = random;

/* ---- Chunks ---- */

export const u16 = (...values) => Buffer.concat(values.map(n => Buffer.of(n >> 8, n & 255)));
export const u32 = (...values) => Buffer.concat(values.map(n => u16(n >>> 16, n & 65535)));

// Letters outside of ASCII are bytes, too.
export function chunk(name, data = Buffer.alloc(0)) {
    const tagged = Buffer.concat([Buffer.from(name, "latin1"), data]);
    return Buffer.concat([u32(data.length), tagged, u32(crc32(tagged))]);
}

const signature = Buffer.from("89504e470d0a1a0a", "hex");
// A file from pairs of a name and data
export const pack = chunks => Buffer.concat([signature, ...chunks.map(([name, data]) => chunk(name, data))]);
// The pairs of a file up to IEND
export function unpack(file) {
    const chunks = [];
    for (let at = 8; at < file.length && chunks.at(-1)?.[0] !== "IEND"; at += 12 + chunks.at(-1)[1].length)
        chunks.push([file.toString("latin1", at + 4, at + 8), file.subarray(at + 8, at + 8 + file.readUInt32BE(at))]);
    return chunks;
}

export const ihdr = (w, h, depth, kind, interlaced = false) => ["IHDR", Buffer.concat([u32(w, h), Buffer.of(depth, kind, 0, 0, interlaced)])];
export const iend = ["IEND", Buffer.alloc(0)];

// Chunks with parts of this data. Some of them are empty.
export function split(data, name, most = 4) {
    const cuts = many(some(most), () => some(data.length + 1)).sort((a, b) => a - b);
    return [0, ...cuts].map((from, i) => [name, data.subarray(from, cuts[i] ?? data.length)]);
}

/* ---- Rows of pixels ----
 *
 * The types of color are 0 for gray, 2 for red, green and blue, 3 for a palette, 4 for gray with alpha, and 6 for colors
 * with alpha. A picture is { w, h, n, values } with n samples for each pixel, row by row. */

export const depths = { 0: [1, 2, 4, 8, 16], 2: [8, 16], 3: [1, 2, 4, 8], 4: [8, 16], 6: [8, 16] };
export const samplesIn = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };
export const types = Object.keys(depths).map(Number);
// The first row and column of each pass, and the steps to the next ones
const adam7 = [[0, 0, 8, 8], [0, 4, 8, 8], [4, 0, 8, 4], [0, 2, 4, 4], [2, 0, 4, 2], [0, 1, 2, 2], [1, 0, 2, 1]];

// The samples of a row in bytes. Bits which are left at the end can have any value.
function bytesOf(samples, depth) {
    if (depth === 16) return u16(...samples);
    const row = Buffer.alloc(Math.ceil(samples.length * depth / 8));
    samples.forEach((v, i) => { row[i * depth >> 3] |= v << 8 - depth - i * depth % 8; });
    row[row.length - 1] |= some(1 << (-samples.length * depth & 7));
    return row;
}

function paeth(a, b, c) {
    const [pa, pb, pc] = [b - c, a - c, a + b - 2 * c].map(Math.abs);
    return pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
}
const filtered = (row, above, unit, filter) => row.map((v, i) => {
    const a = row[i - unit] ?? 0, b = above[i], c = above[i - unit] ?? 0;
    return v - [0, a, b, a + b >> 1, paeth(a, b, c)][filter];
});

// The data of a picture before compression. Each row has one of these filters.
export function scanlines({ w, h, n, values }, depth, interlaced, filters = [0, 1, 2, 3, 4]) {
    const all = [];
    for (const [top, left, down, right] of interlaced ? adam7 : [[0, 0, 1, 1]]) {
        let above;
        for (let y = top; y < h && left < w; y += down) {
            const samples = [], filter = one(filters);
            for (let x = left; x < w; x += right) samples.push(...values.slice(n * (y * w + x), n * (y * w + x + 1)));
            const row = bytesOf(samples, depth);
            all.push(Buffer.of(filter), filtered(row, above ?? Buffer.alloc(row.length), Math.max(1, n * depth >> 3), filter));
            above = row;
        }
    }
    return Buffer.concat(all);
}

export const compress = (data, options) => deflateSync(data, { memLevel: 9, ...options });

// The light of pixels with these samples by the formulas of the document: colors from 0 to 255 which are multiplied
// with alpha. `key` are the samples of the transparent color.
export function looks({ w, h, n, values }, depth, kind, { palette, alphas = [], key, exponent = 1 } = {}) {
    const most = 2 ** depth - 1, level = v => 255 * (v / most) ** exponent;
    return many(w * h, i => {
        const samples = values.slice(n * i, n * (i + 1));
        let [r, g, b, a] = [samples[0], samples[kind & 2 && 1], samples[kind & 2]].map(level);
        a = kind & 4 ? 255 * samples.at(-1) / most : key?.every((v, j) => v === samples[j]) ? 0 : 255;
        // A color that isn't in the palette is black.
        if (kind === 3) [r, g, b, a] = [...(palette[samples[0]] ?? [0, 0, 0]).map(v => 255 * (v / 255) ** exponent), alphas[samples[0]] ?? 255];
        return [r * a / 255, g * a / 255, b * a / 255, a];
    });
}

/* ---- Deflate, bit by bit ---- */

// The extra bits and the smallest value of each symbol for a length or a distance, by the rule behind the tables in
// RFC 1951, 3.2.5
const growing = (bits, first) => bits.map(n => [n, (first += 2 ** n) - 2 ** n]);
const lengths = new Map([...growing([0, 0, 0, 0, ...many(24, i => i >> 2)], 3).map((all, i) => [257 + i, all]), [285, [0, 258]]]);
const distances = new Map(growing([0, 0, ...many(28, i => i >> 1)], 1).entries());
const usual = [[...Array(144).fill(8), ...Array(112).fill(9), ...Array(24).fill(7), ...Array(8).fill(8)], Array(32).fill(5)];
const order = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
const repeating = { 16: 2, 17: 3, 18: 7 };

// The code of each symbol, as a number and how many bits it has (3.2.2)
export function codes(sizes) {
    const found = new Map();
    for (let n = 1, code = 0; n < 16; n++, code *= 2) sizes.forEach((size, symbol) => { if (size === n) found.set(symbol, [code++, n]); });
    return found;
}

export class Bits {
    bits = [];
    // The lowest bit comes first.
    number(value, n) {
        for (let i = 0; i < n; i++) this.bits.push(value >> i & 1);
    }
    // The highest bit comes first.
    code([value, n]) {
        while (n--) this.bits.push(value >> n & 1);
    }
    bytes() {
        const all = Buffer.alloc(Math.ceil(this.bits.length / 8));
        this.bits.forEach((bit, i) => { all[i >> 3] |= bit << i % 8; });
        return all;
    }
}

// The symbols and extra bits for a copy of earlier bytes
export function pair(length, distance) {
    const [s, d] = [[lengths, length], [distances, distance]].map(([table, value]) => [...table].findLast(([, [, first]]) => first <= value));
    return [s[0], length - s[1][1], d[0], distance - d[1][1]];
}

// Literals are numbers, like 256 for the end. Copies are what `pair` gives.
function writeSymbols(bits, items, sizes) {
    const [literals, far] = sizes.map(codes);
    for (const item of items) {
        if (typeof item === "number") {
            bits.code(literals.get(item));
            continue;
        }
        const [s, more, d, behind] = item;
        bits.code(literals.get(s));
        bits.number(more, lengths.get(s)?.[0] ?? 0);
        bits.code(far.get(d));
        bits.number(behind, distances.get(d)?.[0] ?? 0);
    }
}

export function fixed(bits, items, last = true) {
    bits.number(last + 2, 3);
    writeSymbols(bits, items, usual);
}

// A block with its own codes. `runs` can describe their lengths with repetitions, as pairs of a symbol and extra bits.
// `first` has the lengths of the codes for that.
export function dynamic(bits, items, sizes, { last = true, runs = sizes.flat(), first = [...Array(13).fill(4), ...Array(6).fill(5)] } = {}) {
    bits.number(last + 4, 3);
    bits.number(sizes[0].length - 257, 5);
    bits.number(sizes[1].length - 1, 5);
    bits.number(order.length - 4, 4);
    for (const symbol of order) bits.number(first[symbol], 3);
    const table = codes(first);
    for (const run of runs) {
        const [symbol, more] = [run, 0].flat();
        bits.code(table.get(symbol));
        bits.number(more, repeating[symbol] ?? 0);
    }
    writeSymbols(bits, items, sizes);
}

export function stored(bits, data, last = true, wrong = 0) {
    bits.number(last, 3);
    bits.number(0, -bits.bits.length & 7);
    bits.number(data.length, 16);
    bits.number(data.length ^ 0xffff ^ wrong, 16);
    for (const byte of data) bits.number(byte, 8);
}

// The bytes that these symbols mean, behind those that are there
export function expand(items, data = []) {
    const all = [...data];
    for (const item of items) {
        if (typeof item !== "number") for (let i = lengths.get(item[0])[1] + item[1]; i--;) all.push(all.at(-distances.get(item[2])[1] - item[3]));
        else if (item < 256) all.push(item);
    }
    return Buffer.from(all);
}

function adler32(data) {
    let a = 1, b = 0;
    for (const byte of data) b = (b + (a = (a + byte) % 65521)) % 65521;
    return u16(b, a);
}
export const zlibStream = (deflated, data, start = Buffer.of(0x78, 0x9c)) => Buffer.concat([start, deflated, adler32(data)]);

// Decompress up to the end or the first fault: the bytes in front of it, how many bytes the stream has, and the fault if
// there is one. This is slow, but other programs don't say what they found before a fault.
export function inflate(data) {
    const out = [];
    let at = 0, fault;
    const holds = (right, what) => { if (!right) throw fault = new Error(what); };
    const number = n => {
        let value = 0;
        for (let i = 0; i < n; i++, at++) {
            holds(at < 8 * data.length, "the end is missing");
            value += (data[at >> 3] >> at % 8 & 1) * 2 ** i;
        }
        return value;
    };
    // Only a code with a single bit can stand alone.
    const reader = (sizes, alone) => {
        const table = new Map([...codes(sizes)].map(([symbol, [code, n]]) => [2 ** n + code, symbol])), sum = sizes.reduce((all, n) => all + (n && 2 ** -n), 0);
        holds(sum === 1 || alone && sum <= 0.5 && Math.max(...sizes) < 2, "incomplete codes");
        return () => {
            let code = 1;
            while (!table.has(code)) {
                holds(code < 2 ** 15, "an unknown code");
                code = 2 * code + number(1);
            }
            return table.get(code);
        };
    };
    const block = (literal, distance) => {
        for (let s; (s = literal()) !== 256;) {
            if (s < 256) {
                out.push(s);
                continue;
            }
            holds(lengths.has(s), "a length without a meaning");
            const length = lengths.get(s)[1] + number(lengths.get(s)[0]), d = distance();
            holds(distances.has(d), "a distance without a meaning");
            const far = distances.get(d)[1] + number(distances.get(d)[0]);
            holds(far <= out.length, "a distance behind the start");
            for (let i = 0; i < length; i++) out.push(out.at(-far));
        }
    };
    const described = () => {
        const [literals, far, listed] = [number(5) + 257, number(5) + 1, number(4) + 4], first = Array(19).fill(0), sizes = [];
        // zlib also refuses more than 30 distances, but only the use of the last two is wrong.
        holds(literals < 287, "too many codes");
        for (const symbol of order.slice(0, listed)) first[symbol] = number(3);
        const next = reader(first);
        while (sizes.length < literals + far) {
            const s = next(), count = s < 16 ? 1 : (s === 18 ? 11 : 3) + number(repeating[s]);
            holds(s !== 16 || sizes.length, "nothing to repeat");
            sizes.push(...Array(count).fill(s < 16 ? s : s === 16 ? sizes.at(-1) : 0));
        }
        holds(sizes.length === literals + far, "a repetition over the end");
        holds(sizes[256], "no code for the end");
        return [reader(sizes.slice(0, literals), true), reader(sizes.slice(literals), true)];
    };
    try {
        for (let last = 0; !last;) {
            last = number(1);
            const kind = number(2);
            holds(kind < 3, "a fourth kind of blocks");
            if (kind) {
                block(...kind === 1 ? usual.map(sizes => reader(sizes)) : described());
                continue;
            }
            at = Math.ceil(at / 8) * 8;
            const size = number(16);
            holds((size ^ number(16)) === 0xffff, "the length of a stored block");
            for (let i = 0; i < size; i++) out.push(number(8));
        }
    } catch (error) {
        if (error !== fault) throw error;
    }
    return { found: Buffer.from(out), size: Math.ceil(at / 8), fault: fault?.message };
}

/* ---- Metadata ---- */

// EXIF data with two tags. The second one is the unit of the resolution.
export function exif(orientation, big = true) {
    const numbers = [[42, 2], [8, 4], [2, 2], [0x112, 2], [3, 2], [1, 4], [orientation, 2], [0, 2], [0x128, 2], [3, 2], [1, 4], [2, 2], [0, 2], [0, 4]].map(([value, size]) => {
        const bytes = u32(value).subarray(4 - size);
        return big ? bytes : bytes.reverse();
    });
    return Buffer.concat([Buffer.from(big ? "MM" : "II"), ...numbers]);
}

export const gamma = n => ["gAMA", u32(n)];
// The exponent of a gAMA chunk (13.13), if it has one that decoders use
export const decoding = n => n >= 1000 && n <= 1e7 && !(n >= 43182 && n <= 47847) ? 1 / (n * 2.2 / 100000) : 1;

// Repeat the text so that even a large profile fits in a small file. `more` makes its first number wrong.
export function icc({ space = "RGB ", mark = "acsp", more = 0, version = 2, kind = "mntr", size = 444 } = {}) {
    const text = Buffer.alloc(size - 144, Buffer.from(many(300, () => 65 + some(25)))), latin = text => Buffer.from(text, "latin1");
    return Buffer.concat([u32(144 + text.length + more), latin("none"), Buffer.of(version, 0, 0, 0), latin(kind + space + "XYZ "), u16(2026, 12, 24, 0, 0, 0), latin(mark),
        Buffer.alloc(28), u32(0xf6d6, 0x10000, 0xd32d), Buffer.alloc(48), u32(1), latin("cprt"), u32(144, text.length), text]);
}
export const iccp = (profile, { name = "small", method = 0, change = stream => stream } = {}) =>
    ["iCCP", Buffer.concat([Buffer.from(name), Buffer.of(0, method), change(deflateSync(profile))])];

/* ---- Random pictures ---- */

// Noise, slopes, or a few values
export function samplesFor(w, h, depth, kind) {
    const n = samplesIn[kind], most = 2 ** depth, style = some(3), few = many(4, () => some(most)), [across, down] = [0, 1].map(() => many(n, () => some(9))), start = some(most);
    return { w, h, n, values: many(w * h * n, i => {
        const at = Math.floor(i / n), step = Math.max(1, most >> 8);
        return [some(most), (at % w * across[i % n] + Math.floor(at / w) * down[i % n]) * step + start & most - 1, one(few)][style];
    }) };
}

// A palette, and some transparency if it's wanted: chunks, and what `looks` has to know
export function colorChunks({ n, values }, kind, hidden) {
    if (kind === 3) {
        const palette = many(values.reduce((a, b) => Math.max(a, b)) + 1, () => [...noise(3)]), alphas = hidden ? [...noise(1 + some(palette.length))] : [];
        return [[["PLTE", Buffer.from(palette.flat())], ...hidden ? [["tRNS", Buffer.from(alphas)]] : []], { palette, alphas }];
    }
    const at = n * some(values.length / n), key = values.slice(at, at + n);
    return hidden ? [[["tRNS", u16(...key)]], { key }] : [[], {}];
}
