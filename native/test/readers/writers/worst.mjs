// Valid files that take as long as possible to read, compared with their size and their pixels
import { readFileSync } from "node:fs";
import sharp from "sharp";
import { apngOf } from "../../../../test/inputs.mjs";
import * as png from "./png.mjs";
import { anim, anmf, Bits, chunk, Code, flags, normal, only, riff, vp8x, withBits, withGroups } from "./webp.mjs";
import { chance, many } from "../sources.mjs";

/* ---- Lossless WebP ---- */

// Every code has just one symbol. The transform still has to visit all the pixels, either to
// look up their colors or to predict each one from the four around it (mode 10).
function oneTransform(colors) {
    const codes = green => [green, 0, 0, 255, 0].flatMap(symbol => only(symbol));
    const transform = colors ? [[3, 2], [colors - 1, 8]] : [[0, 2], [5, 3]];
    return withBits(1088, 1024, [1, 1], ...transform, [0, 1], ...codes(colors ? 1 : 10), [0, 3], ...codes(1));
}

// A lossless picture whose tiles of 4 × 4 pixels have these groups of codes. The codes of a group are as long as possible, and
// a copy of four pixels only takes a single bit.
export function groupsOfCodes(w, h, group, cache = 11) {
    const bits = new Bits(), write = numbers => numbers.forEach(some => bits.put(...some)), across = w + 3 >> 2, tiles = many(across * (h + 3 >> 2), i => group(i % across, Math.floor(i / across)));
    const byte = new Code(many(256, i => [i, 8])), black = [...only(0), ...only(0), ...only(255), ...only(0)];
    write([[0x2f, 8], [w - 1, 14], [h - 1, 14], [0, 4], [0, 1], [1, 1], [cache, 4], [1, 1], [0, 3], [0, 1]]);
    write([...normal(many(280, i => i < 256 ? 8 : 0)), ...normal(Array(256).fill(8)), ...black.slice(4)]);
    for (const tile of tiles) [tile & 255, tile >> 8].forEach(symbol => byte.put(bits, symbol));
    const size = 280 + 2 ** cache, short = new Map([[259, 1], [0, 2]]), rest = many(size, i => i).filter(symbol => !short.has(symbol));
    const depth = Math.ceil(Math.log2(rest.length)), early = 2 ** depth - rest.length;
    const green = new Code([...short, ...rest.map((symbol, i) => [symbol, depth + (i < early ? 1 : 2)])]);
    const one = [...normal(many(size, symbol => green.lengths.get(symbol))), ...black];
    for (let left = tiles.reduce((most, i) => Math.max(most, i)); left >= 0; left--) write(one);
    for (let x = 0; x < w; x++) green.put(bits, 0);
    // The distance 1 is the pixel above.
    for (let y = 1; y < h; y++) for (let x = 0; x < w; x += 4) x + 4 <= w ? green.put(bits, 259) : many(w - x, () => green.put(bits, 0));
    return riff(chunk("VP8L", bits.bytes()));
}

// A picture with 720 groups. A program doesn't have room for the tables of all of them, and each line of tiles needs 256 others.
const manyGroups = () => chunk("VP8L", withGroups(1024, 64, many(4096, i => i % 720)).data);

export function framesWithGroups(count) {
    const frame = manyGroups();
    return riff(vp8x(flags.animation, 1024, 64), anim(), ...many(count, () => anmf([0, 0, 1024, 64], 20, 0, frame)));
}

// Each tile is the same WebP file.
export function tilesWithGroups(count) {
    const file = riff(manyGroups()), shared = n => many(count, () => n);
    return tiffFile(file, [[256, 1024], [257, 64 * count], [258, 8, 8, 8, 8], [259, 50001], [262, 2], [277, 4], [322, 1024], [323, 64], [324, ...shared(8)], [325, ...shared(file.length)], [338, 2]]);
}

// A code for the first 2^length symbols, whose codewords all have this length. It takes less than 10 bytes: with only one length,
// nothing has to say which one a symbol has. Or the first three have other ones, and then it takes at least a bit for each symbol.
const lengthsOf = (length, mixed) => many(2 ** length, i => mixed && i < 3 ? length + (i ? 1 : -1) : length);
function codeOf(length, mixed) {
    const order = [17, 18, 0, 1, 2, 3, 4, 5, 16, 6, 7, 8, 9, 10, 11, 12], used = mixed ? [length, length - 1, length + 1] : [length], half = length + 1 >> 1;
    const count = Math.max(...used.map(i => order.indexOf(i))) + 1;
    return [[0, 1], [count - 4, 4], ...many(count, i => [order[i] === length ? 1 : used.includes(order[i]) ? 2 : 0, 3]),
        [1, 1], [half - 1, 3], [2 ** length - 2, 2 * half], ...mixed ? lengthsOf(length, true).map(i => i === length ? [0, 1] : [i < length ? 1 : 3, 2]) : []];
}

// A picture whose tiles of 4 × 4 pixels take turns with so many groups of codes. Their tables are as large as possible.
function largeCodes(w, h, groups, mixed) {
    const bits = new Bits(), write = numbers => numbers.forEach(some => bits.put(...some)), byte = new Code(many(256, i => [i, 8]));
    write([[0x2f, 8], [w - 1, 14], [h - 1, 14], [0, 4], [0, 1], [1, 1], [11, 4], [1, 1], [0, 3], [0, 1]]);
    write([...codeOf(8), ...codeOf(8), ...only(0), ...only(0), ...only(0)]);
    for (let i = 0; i < w * h / 16; i++) [i % groups & 255, i % groups >> 8].forEach(symbol => byte.put(bits, symbol));
    const one = [...codeOf(11, mixed), ...many(3, () => codeOf(8, mixed)).flat(), ...only(0)], [green, color] = [11, 8].map(length => new Code(lengthsOf(length, mixed).map((some, i) => [i, some])));
    for (let i = 0; i < groups; i++) write(one);
    for (let x = 0; x < w; x++) [green, color, color, color].forEach((code, i) => code.put(bits, i === 3 ? 255 : 0));
    // A line of tiles starts with a copy of the pixels above. 259 is one of 4 pixels, and 278 one of 2049 to 3072.
    for (let y = 0; y < h; y += 4) {
        if (y) for (let x = 0; x < w; x += 4) green.put(bits, 259);
        green.put(bits, 278);
        bits.put(1023, 10);
    }
    return chunk("VP8L", bits.bytes());
}

// An animation that builds as many tables again as it may: each line of tiles in its first frames needs other ones. Some more
// frames have as many groups as a program can keep, and the rest only adds pixels.
export function framesWithLargeCodes(count, more, mixed) {
    const w = 1024, h = 64, again = largeCodes(w, h, 500, mixed), kept = largeCodes(w, h, 320, mixed), bits = new Bits();
    [[0x2f, 8], [w - 1, 14], [h - 1, 14], [0, 4], [0, 3], ...many(5, () => only(0)).flat()].forEach(some => bits.put(...some));
    const empty = chunk("VP8L", bits.bytes()), first = Math.floor((4096 + Math.min(count * w * h, 2 ** 26) / 1024) / (w * h / 16));
    return riff(vp8x(flags.animation, w, h), anim(), ...many(count, i => anmf([0, 0, w, h], 20, 0, i < first ? again : i < first + more ? kept : empty)));
}

/* ---- PNG ---- */

// Nonzero differences keep the chains going. Alternating filters prevent decoding two rows
// together. With short blocks, the reader also builds many tables of lengths and distances.
function filteredRows(type, filters, short = false) {
    const w = 768, h = 512, stride = w * png.samplesIn[type] + 1;
    const rows = short ? chance(1).noise(h * stride).map(x => x % 4) : Buffer.alloc(h * stride, 11);
    for (let y = 0; y < h; y++) rows[y * stride] = filters[y % filters.length];
    const data = png.compress(rows, short ? { level: 1, memLevel: 1 } : {});
    return png.pack([png.ihdr(w, h, 8, type), ["IDAT", data], png.iend]);
}

// A black gray picture with 1000 columns. Each of its bytes has a block with codes of its own.
export function blocksForBytes(h) {
    const block = last => {
        const bits = new png.Bits(), none = Array(255).fill(0);
        // 18 means 11 to 138 zeros.
        png.dynamic(bits, [0, 256], [[1, ...none, 1], [1]], { last, runs: [1, [18, 127], [18, 106], 1, 1], first: many(19, i => i === 1 || i === 18 ? 1 : 0) });
        return bits.bits;
    };
    // Eight blocks have whole bytes.
    const count = 1001 * h, eight = new png.Bits(), rest = new png.Bits();
    for (let i = 0; i < 8; i++) eight.bits.push(...block(false));
    for (let i = count - count % 8 - 8; i < count; i++) rest.bits.push(...block(i === count - 1));
    const data = png.zlibStream(Buffer.concat([...Array(Math.floor(count / 8) - 1).fill(eight.bytes()), rest.bytes()]), Buffer.alloc(count));
    return png.pack([png.ihdr(1000, h, 8, 0), ["IDAT", data], png.iend]);
}

// Only the header of a profile too large to keep should be decompressed.
function largeProfile() {
    const profile = png.icc({ size: 8 << 20 });
    profile.fill(65, 4 << 20);
    return png.pack([png.ihdr(1, 1, 8, 2), png.iccp(profile), png.gamma(100000), ["IDAT", png.compress(Buffer.of(0, 64, 128, 192))], png.iend]);
}

/* ---- GIF ---- */

const u16 = (...values) => values.flatMap(n => [n & 255, n >> 8]), palette = Buffer.from(many(768, i => i * 7 & 255));
const gifFile = (w, h, ...content) => Buffer.concat([Buffer.from("GIF89a"), Buffer.from([...u16(w, h), 0xf7, 0, 0]), palette, ...content, Buffer.of(0x3b)]);

// A picture where the table starts again before each pixel. Codes have three bits: 4 starts again, and 5 is the end.
const four = Buffer.alloc(3);
four.writeUIntLE([4, 0, 4, 1, 4, 2, 4, 3].reduceRight((all, code) => all << 3 | code), 0, 3);
function cleared(x, y, w, h) {
    const data = Buffer.concat([...Array(w * h / 4).fill(four), Buffer.of(5)]);
    const parts = many(Math.ceil(data.length / 255), i => data.subarray(255 * i, 255 * i + 255)).flatMap(part => [Buffer.of(part.length), part]);
    return Buffer.concat([Buffer.from([0x2c, ...u16(x, y, w, h), 0, 2]), ...parts, Buffer.of(0)]);
}
export const clearedPixels = side => gifFile(side, side, cleared(0, 0, side, side));

// Frames that hide a part of the first one. Then this comes back.
export const restoredParts = side => gifFile(side, side, ...many(5, i => Buffer.concat([Buffer.from([0x21, 0xf9, 4, i ? 3 << 2 : 4, 9, 0, 0, 0]),
    i ? cleared(i * 7, i * 11, side / 2, side / 4) : cleared(0, 0, side, side)])));

// Each frame has a palette and changes one pixel of 256 × 256, which is restored afterwards.
export const smallFrames = count => gifFile(256, 256, ...many(count, i =>
    Buffer.concat([Buffer.from([0x21, 0xf9, 4, 3 << 2, 2, 0, 0, 0, 0x2c, ...u16(i % 256, i >> 8, 1, 1), 0x87]), palette, Buffer.of(2, 2, 4 | (i & 3) << 3 | 5 << 6 & 255, 5 >> 2, 0)])));

/* ---- BMP ---- */

// A picture with 8 bits for each pixel, where each run has one of them
export function shortRuns(side) {
    const runs = Buffer.from([...many(side, () => [...many(side, x => [1, x & 255]), 0, 0]), 0, 1].flat(2)), head = Buffer.alloc(1078);
    head.write("BM");
    [[2, head.length + runs.length], [10, 1078], [14, 40], [18, side], [22, side], [26, 8 << 16 | 1], [30, 1], [34, runs.length]].forEach(([at, value]) => head.writeUInt32LE(value, at));
    return Buffer.concat([head, runs]);
}

/* ---- TIFF ---- */

// A TIFF file from these tags, which are pairs of a number and its values. The data is at byte 8. A buffer has plain bytes.
export function tiffFile(data, tags) {
    const at = 8 + data.length + data.length % 2, table = Buffer.alloc(6 + 12 * tags.length), more = [];
    let next = at + table.length;
    table.writeUInt16LE(tags.length);
    tags.forEach(([tag, ...values], i) => {
        const bytes = Buffer.isBuffer(values[0]), place = 2 + 12 * i, numbers = bytes ? values[0] : Buffer.from(Uint32Array.from(values).buffer);
        table.writeUInt16LE(tag, place);
        table.writeUInt16LE(bytes ? 7 : 4, place + 2);
        table.writeUInt32LE(bytes ? numbers.length : values.length, place + 4);
        if (numbers.length === 4) return numbers.copy(table, place + 8);
        table.writeUInt32LE(next, place + 8);
        more.push(numbers);
        next += numbers.length;
    });
    const head = Buffer.from("II*\0\0\0\0\0");
    head.writeUInt32LE(at, 4);
    return Buffer.concat([head, data, Buffer.alloc(data.length % 2), table, ...more]);
}

// Many strips with a single row, or tiles, which all have the same data. It begins with codes that give no pixels.
export function sharedData(kind, w, h, size, tile = 0) {
    const [compression, data] = {
        packbits: () => [32773, Buffer.concat([Buffer.alloc(size - 2, 128), Buffer.of(0, 77)])],
        // Nine bits for each code. 256 clears the table, and 257 is the end.
        lzw: () => {
            const codes = Math.floor(size * 8 / 9), bytes = Buffer.alloc(size);
            for (let i = 0; i < codes; i++) {
                const code = (i < codes - 2 ? 256 : i < codes - 1 ? 77 : 257) << 7 - i * 9 % 8, at = i * 9 >> 3;
                bytes[at] |= code >> 8;
                bytes[at + 1] |= code & 255;
            }
            return [5, bytes];
        },
    }[kind]();
    const count = tile ? Math.ceil(w / tile) * Math.ceil(h / tile) : h, places = Array(count).fill(8), sizes = Array(count).fill(size);
    return tiffFile(data, [[256, w], [257, h], [258, 8], [259, compression], [262, 1], ...tile ? [] : [[273, ...places]], [277, 1],
        ...tile ? [[322, tile], [323, tile], [324, ...places], [325, ...sizes]] : [[278, 1], [279, ...sizes]]]);
}

// A gray picture as a single strip with LZW. Its table gets full, and then nothing starts it again.
export function fullTable(w, h) {
    const bytes = Buffer.alloc(w * h * 3 / 2 + 8);
    let at = 0;
    const put = (code, width) => {
        for (let i = width - 1; i >= 0; i--, at++) bytes[at >> 3] |= (code >> i & 1) << 7 - at % 8;
    };
    put(256, 9);
    for (let i = 0; i < w * h; i++) put(i * 7 + (i >> 8) & 255, Math.min(12, Math.floor(Math.log2(258 + i)) + 1));
    put(257, 12);
    const size = at + 7 >> 3;
    return tiffFile(bytes.subarray(0, size), [[256, w], [257, h], [258, 8], [259, 5], [262, 1], [273, 8], [277, 1], [278, h], [279, size]]);
}

// Red, green and blue, and two samples that nobody knows
export const extraSamples = (w, h) => tiffFile(Buffer.from(many(5 * w * h, i => i * 7 & 255)), [[256, w], [257, h], [258, 8, 8, 8, 8, 8], [259, 1], [262, 2], [273, 8], [277, 5],
    [278, h], [279, 5 * w * h], [338, 0, 0]]);

/* ---- JPEG ---- */

const segment = (marker, ...data) => Buffer.of(255, marker, data.length + 2 >> 8, data.length + 2 & 255, ...data);

// Whole bytes from numbers with their counts of bits. Ones fill the last byte, and a zero is behind each 255.
function entropy(numbers) {
    const bits = numbers.flatMap(([value, count]) => many(count, i => value >> count - 1 - i & 1));
    while (bits.length % 8) bits.push(1);
    return Buffer.from(many(bits.length / 8, i => bits.slice(8 * i, 8 * i + 8).reduce((byte, bit) => 2 * byte + bit)).flatMap(byte => byte === 255 ? [255, 0] : [byte]));
}

// A gray progressive file with `count` scans for bits of coefficients, which all say that nothing changes. First they have the
// next bit of one coefficient after the other, and then they start again with the last one.
export function manyScans(w, h, count) {
    const blocks = Math.ceil(w / 8) * Math.ceil(h / 8), ends = [];
    // One code ends up to 32767 blocks. Its symbol is 0xe0, and 0x00 ends a single one. Both codes have two bits.
    for (let left = blocks; left;) {
        const some = left < 16384 ? 1 : Math.min(left, 32767);
        ends.push(...some > 1 ? [[0, 2], [some - 16384, 14]] : [[1, 2]]);
        left -= some;
    }
    const empty = entropy(ends);
    const scan = (k, high, low, data) => Buffer.concat([segment(0xda, 1, 1, 0, k, k, high << 4 | low), data]);
    return Buffer.concat([Buffer.of(255, 0xd8), segment(0xdb, 0, ...Array(64).fill(1)), segment(0xc2, 8, h >> 8, h & 255, w >> 8, w & 255, 1, 1, 0x11, 0),
        segment(0xc4, 0, 1, ...Array(15).fill(0), 0), segment(0xc4, 0x10, 0, 2, ...Array(14).fill(0), 0xe0, 0),
        scan(0, 0, 0, entropy(many(blocks, () => [0, 1]))),
        ...many(count - 1, i => i < 63 * 14 ? scan(1 + Math.floor(i / 14), i % 14 ? 14 - i % 14 : 0, 13 - i % 14, empty) : scan(63, 0, 0, empty)), Buffer.of(255, 0xd9)]);
}

// Two columns of tiles with 16 × 16 gray pixels, and this many bytes of tables that all of them share. Their JPEG data can
// have fewer rows.
export function sharedTables(tiles, size, rows = 16) {
    const one = segment(0xc4, 0, 1, ...Array(15).fill(0), 0), tables = Buffer.concat([Buffer.of(255, 0xd8), segment(0xdb, 0, ...Array(64).fill(1)),
        ...many(Math.ceil(size / one.length), () => one), segment(0xc4, 0x10, 1, ...Array(15).fill(0), 0), Buffer.of(255, 0xd9)]);
    const tile = Buffer.concat([Buffer.of(255, 0xd8), segment(0xc0, 8, 0, rows, 0, 16, 1, 1, 0x11, 0), segment(0xda, 1, 1, 0, 0, 63, 0), Buffer.of(0, 255, 0xd9)]);
    return tiffFile(Buffer.concat(many(tiles, () => tile)), [[256, 32], [257, 8 * tiles], [258, 8], [259, 7], [262, 1], [277, 1], [322, 16], [323, 16],
        [324, ...many(tiles, i => 8 + i * tile.length)], [325, ...Array(tiles).fill(tile.length)], [347, tables]]);
}

// The same with the old kind of JPEG data. All tiles share their data, and each color has large tables of its own.
export function oldTiles(tiles) {
    const codes = (few, count) => Buffer.from([...Array(8).fill(0), few, count - few, ...Array(6).fill(0), ...many(count, i => i)]);
    const kinds = [Buffer.alloc(64, 1), codes(12, 12), codes(255, 256)], data = [Buffer.alloc(32)], places = [];
    let next = 8 + data[0].length;
    for (const table of kinds) places.push(many(3, i => next + i * table.length)), data.push(table, table, table), next += 3 * table.length;
    return tiffFile(Buffer.concat(data), [[256, 32], [257, 8 * tiles], [258, 8, 8, 8], [259, 6], [262, 6], [277, 3], [322, 16], [323, 16],
        [324, ...Array(tiles).fill(8)], [325, ...Array(tiles).fill(32)], [512, 1], ...places.map((list, i) => [519 + i, ...list]), [530, 1, 1]]);
}

// A black gray picture of whole blocks with a restart marker behind each of them
export function restarts(side) {
    const count = (side / 8) ** 2, sides = [side >> 8, side & 255, side >> 8, side & 255], one = kind => segment(0xc4, kind, 1, ...Array(15).fill(0), 0);
    return Buffer.concat([Buffer.of(255, 0xd8), segment(0xdb, 0, ...Array(64).fill(1)), segment(0xc0, 8, ...sides, 1, 1, 0x11, 0), one(0), one(0x10),
        segment(0xdd, 0, 1), segment(0xda, 1, 1, 0, 0, 63, 0), Buffer.from(many(count, i => [0x3f, 255, i + 1 < count ? 0xd0 + i % 8 : 0xd9]).flat())]);
}

// Table D.3 of T.81: for each state, the chance of the rarer decision, and the states after it and after the other one
const rates = [...readFileSync(new URL("../../../jpeg-rare.h", import.meta.url), "latin1").matchAll(/\{ (0x\w{4}), (\d+), (\d+) \}/g)].map(found => found.slice(1).map(Number));

// An encoder for decisions (T.81, D.1). Each has a place in `states`.
class Decisions {
    code = 0;
    range = 0x10000;
    left = 11;
    out = [];
    // The last bytes can still get larger by a carry.
    byte(value) {
        if (value > 255) {
            let i = this.out.length - 1;
            for (; this.out[i] === 255; i--) this.out[i] = 0;
            this.out[i]++;
        }
        this.out.push(value & 255);
    }
    put(states, place, decision) {
        const state = states[place], [less, afterLess, afterMore] = rates[state & 127] ?? [0x5a1d, 113, 113], rare = decision !== state >> 7;
        this.range -= less;
        if (rare ? this.range >= less : this.range < 0x8000 && this.range < less) {
            this.code += this.range;
            this.range = less;
        }
        if (!rare && this.range >= 0x8000) return;
        states[place] = (state & 128) ^ (rare ? afterLess : afterMore);
        while (this.range < 0x8000) {
            this.range *= 2;
            this.code *= 2;
            if (!--this.left) {
                this.byte(Math.floor(this.code / 2 ** 19));
                this.code %= 2 ** 19;
                this.left = 8;
            }
        }
    }
    bytes() {
        this.code *= 2 ** this.left;
        for (const shift of [19, 11, 3]) {
            this.byte(Math.floor(this.code / 2 ** shift));
            this.code %= 2 ** shift;
        }
        return Buffer.from(this.out.flatMap(byte => byte === 255 ? [255, 0] : [byte]));
    }
}

// A gray file with arithmetic coding, where all but the first coefficient of each block are 513 or -513. This takes 23 decisions
// for each of them, and nearly all are easy to predict.
export function manyDecisions(side) {
    const out = new Decisions(), average = new Uint8Array(64), others = new Uint8Array(256), even = new Uint8Array([113]), { some } = chance(3);
    for (let left = (side / 8) ** 2; left; left--) {
        out.put(average, 0, 0);
        for (let k = 1; k < 64; k++) {
            const place = 3 * k - 3, more = k <= 5 ? 189 : 217;
            for (const [at, decision] of [[place, 0], [place + 1, 1]]) out.put(others, at, decision);
            out.put(even, 0, some(2));
            for (const [at, decision] of [[place + 2, 1], [place + 2, 1], ...many(9, i => [more + i, Number(i < 8)]), ...many(9, () => [more + 8 + 14, 0])]) out.put(others, at, decision);
        }
    }
    const sides = [side >> 8, side & 255, side >> 8, side & 255];
    return Buffer.concat([Buffer.of(255, 0xd8), segment(0xdb, 0, ...Array(64).fill(1)), segment(0xc9, 8, ...sides, 1, 1, 0x11, 0), segment(0xda, 1, 1, 0, 0, 63, 0), out.bytes(), Buffer.of(255, 0xd9)]);
}

// Random numbers with codes as long as possible. Each length from 1 to 16 bits has a single code, and the last one is for `symbol`.
const longest = (kind, symbol) => segment(0xc4, kind, ...Array(16).fill(1), ...many(17, i => i).filter(i => i !== symbol).slice(0, 15), symbol);
const longNumbers = (count, size) => {
    const { some } = chance(5);
    return entropy(many(count, () => [[0xfffe, 16], [some(2 ** size), size]]).flat());
};

// A gray lossless file, whose samples have 16 bits. Each one takes 31 bits.
export function losslessNoise(side) {
    const sides = [side >> 8, side & 255, side >> 8, side & 255];
    return Buffer.concat([Buffer.of(255, 0xd8), segment(0xc3, 16, ...sides, 1, 1, 0x11, 0), longest(0, 15), segment(0xda, 1, 1, 0, 7, 0, 0), longNumbers(side * side, 15), Buffer.of(255, 0xd9)]);
}

// A gray file with samples of 12 bits, or 8. Each coefficient takes 26 bits.
export function longCoefficients(side, bits) {
    const sides = [side >> 8, side & 255, side >> 8, side & 255];
    return Buffer.concat([Buffer.of(255, 0xd8), segment(0xdb, 0, ...Array(64).fill(1)), segment(0xc1, bits, ...sides, 1, 1, 0x11, 0), longest(0, 10), longest(0x10, 10),
        segment(0xda, 1, 1, 0, 0, 63, 0), longNumbers(side * side, 10), Buffer.of(255, 0xd9)]);
}

// A gray picture with three coefficients behind 16 zeros each, and some more behind these. The code for 16 zeros has only four
// bits. So a look-up for several codes finds more coefficients than it can pass at once.
export function farCoefficients(side) {
    const { some } = chance(9), sides = [side >> 8, side & 255, side >> 8, side & 255], one = () => [[2, 2], [some(2), 1]], codes = (kind, ...symbols) => segment(0xc4, kind, ...many(16, i => i < symbols.length ? 1 : 0), ...symbols);
    const block = () => [...one(), ...many(3, () => [[14, 4], ...one()]).flat(), ...many(some(4), one).flat(), [0, 1]];
    return Buffer.concat([Buffer.of(255, 0xd8), segment(0xdb, 0, ...Array(64).fill(1)), segment(0xc0, 8, ...sides, 1, 1, 0x11, 0), codes(0, 0, 1, 2), codes(0x10, 0, 1, 0x11, 0xf0),
        segment(0xda, 1, 1, 0, 0, 63, 0), entropy(many((side / 8) ** 2, block).flat()), Buffer.of(255, 0xd9)]);
}

// A gray picture with random blocks, and a restart marker behind so many of them. A code of n bits stands for the number n - 1,
// which is how many bits follow. For all but the first coefficient, 0 ends the block. Bytes of 255 may precede a marker.
export function randomBlocks(side, every, fill = 0) {
    const { some } = chance(7), sides = [side >> 8, side & 255, side >> 8, side & 255], code = size => [2 ** (size + 1) - 2, size + 1], number = size => [code(size), [some(2 ** size), size]];
    const block = () => [...number(1 + some(4)), ...many(some(9) ? some(12) : 62, () => number(1 + some(6))).flat(), code(0)], count = (side / 8) ** 2;
    const codes = kind => segment(0xc4, kind, ...many(16, i => i < 12 ? 1 : 0), ...many(12, i => i)), parts = Math.ceil(count / every);
    return Buffer.concat([Buffer.of(255, 0xd8), segment(0xdb, 0, ...Array(64).fill(1)), segment(0xc0, 8, ...sides, 1, 1, 0x11, 0), codes(0), codes(0x10), segment(0xdd, every >> 8, every & 255),
        segment(0xda, 1, 1, 0, 0, 63, 0), ...many(parts, i => Buffer.concat([entropy(many(Math.min(every, count - i * every), block).flat()), Buffer.of(...Array(fill + 1).fill(255), i + 1 < parts ? 0xd0 + i % 8 : 0xd9)]))]);
}

/* ---- Tags ---- */

const directory = (count, entry) => Buffer.concat([Buffer.from("II*\0\x08\0\0\0", "latin1"), Buffer.from(u16(count)), ...many(count, i => entry(i))]);
// Tags that nobody knows, with a single short integer
const unknownTag = i => Buffer.from([...u16(0x9000 + i % 4096, 3), 1, 0, 0, 0, 1, 0, 0, 0]);

// Pictures with as many tags as possible in their metadata: a PNG file with 65,535, a JPEG file with 5,000 in each segment, and a
// TIFF file, where they come behind those that are necessary
export const manyTags = {
    png: () => png.pack([png.ihdr(1, 1, 8, 0), ["eXIf", Buffer.concat([directory(65535, unknownTag), Buffer.alloc(4)])], ["IDAT", png.compress(Buffer.of(0, 7))], png.iend]),
    jpeg: count => {
        const exif = segment(0xe1, ...Buffer.from("Exif\0\0"), ...directory(5000, unknownTag), 0, 0, 0, 0), file = manyScans(8, 8, 1);
        return Buffer.concat([file.subarray(0, 2), ...Array(count).fill(exif), file.subarray(2)]);
    },
    tiff: count => tiffFile(Buffer.of(7, 0), [[256, 1], [257, 1], [258, 8], [259, 1], [262, 1], [273, 8], [277, 1], [278, 1], [279, 1], ...many(count, i => [0x9000 + (i >> 4), 1])]),
};

/* ---- All of them ---- */

const noise = (side, channels = 3) => sharp(chance(1).noise(side * side * channels), { raw: { width: side, height: side, channels } });
const limit = "LIMIT_EXCEEDED", whole = {};

// What makes each file, what our package says about it, and options that need all of it, if that isn't a width of 16. The files can be
// about as large as they may.
export function worstFiles(largest = false) {
    const size = (usual, large) => largest ? large : usual;
    return {
        // Each one of 444 groups is in the first lines, and then two of them take turns.
        "webp: two of many groups in turns": [() => groupsOfCodes(1024, 1024, (x, y) => y < 2 ? (256 * y + x) % 444 : y % 25 + 419 * (x & 1))],
        "webp: 250 other groups in each line": [() => groupsOfCodes(1000, 1000, (x, y) => (250 * y + x) % 750), limit],
        "webp: frames with other groups in each line": [() => framesWithGroups(3), limit],
        "webp: frames with large codes": [() => framesWithLargeCodes(...size([100, 5], [2000, 280]))],
        "webp: frames with large codes of several lengths": [() => framesWithLargeCodes(...size([100, 2], [2000, 33]), true)],
        "webp: lossy noise": [() => noise(size(512, 1750)).webp({ quality: 100, effort: 0 }).toBuffer()],
        "webp: four colors": [() => oneTransform(4)],
        "webp: 64 colors": [() => oneTransform(64)],
        "webp: predictions from four neighbors": [() => oneTransform(0)],
        "png: Sub in short blocks": [() => filteredRows(6, [1], true)],
        "png: Up": [() => filteredRows(6, [2])],
        "png: Paeth in pairs": [() => filteredRows(6, [4])],
        "png: Average and Paeth in turns": [() => filteredRows(6, [3, 4])],
        "png: Average on gray samples": [() => filteredRows(0, [3])],
        "png: a block for each byte": [() => blocksForBytes(size(100, 700))],
        "png: a large color profile": [largeProfile],
        "png: tiny frames with gamma correction": [() => apngOf(1, 1, {
            type: 0, depth: 16, chunks: [png.chunk(...png.gamma(100000))],
            frames: many(2000, i => ({ x: 0, y: 0, w: 1, h: 1, rows: Buffer.of(0, i % 2 * 255, 0), delay: 1, unit: 10, gone: 0, blend: 0 })),
        })],
        "png: noise": [() => noise(size(512, 1600)).png({ compressionLevel: 1 }).toBuffer()],
        "png: interlaced noise with 16 bits": [() => noise(size(512, 1100)).toColourspace("rgb16").png({ compressionLevel: 1, progressive: true }).toBuffer()],
        "gif: a new table for each pixel": [() => clearedPixels(size(1000, 3300))],
        "gif: frames with a single pixel": [() => smallFrames(size(100, 2000))],
        "bmp: runs of a single pixel": [() => shortRuns(size(500, 2000))],
        "tiff: strips that share as much as they may": [() => largest ? sharedData("lzw", 1, 4, 8200000) : sharedData("lzw", 1, 8192, 160)],
        "tiff: strips that share too much": [() => sharedData("lzw", 1, 8192, 1000), limit],
        "tiff: tiles that share too much": [() => sharedData("packbits", 1024, 1024, 10000, 16), limit],
        "tiff: tiles that are WebP files with many groups": [() => tilesWithGroups(3), limit],
        "tiff: tiles that share tables": [() => sharedTables(1000, 3500)],
        "tiff: tiles that share large tables": [() => sharedTables(1000, 200000), limit],
        "tiff: tiles with old JPEG data that share tables": [() => oldTiles(1000)],
        "tiff: small tiles with JPEG data": [() => noise(size(512, 2048), 1).tiff({ compression: "jpeg", quality: 50, tile: true, tileWidth: 16, tileHeight: 16 }).toBuffer()],
        "jpeg: a scan for each bit": [() => manyScans(...size([1448, 1448], [8000, 6500]), 63 * 14 + 1), "read", size(whole, { width: 2000 })],
        "jpeg: scans without end": [() => manyScans(1448, 1448, 20000), "DECODE_FAILED", whole],
        "jpeg: a restart marker for each block": [() => restarts(size(2048, 7168))],
        "jpeg: many decisions with arithmetic coding": [() => manyDecisions(size(256, 1024)), "read", whole],
        "jpeg: lossless noise with 16 bits": [() => losslessNoise(size(256, 1440)), "read", whole],
        "jpeg: the longest codes with 12 bits": [() => longCoefficients(size(256, 1536), 12), "read", whole],
        "jpeg: the longest codes with 8 bits": [() => longCoefficients(size(256, 1536), 8), "read", whole],
        "png: 65,535 tags": [() => manyTags.png()],
        "jpeg: 5000 tags in each segment": [() => manyTags.jpeg(size(10, 130))],
        "tiff: many tags": [() => manyTags.tiff(4000)],
        "jpeg: noise in many scans": [() => noise(size(512, 1600)).jpeg({ quality: 100, progressive: true, chromaSubsampling: "4:4:4" }).toBuffer(), "read", whole],
    };
}
