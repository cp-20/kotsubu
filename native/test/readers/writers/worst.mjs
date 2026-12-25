// Valid files that take as long as possible to read, compared with their size and their pixels
import * as png from "./png.mjs";
import { anim, anmf, Bits, chunk, Code, flags, normal, only, riff, vp8x, withGroups } from "./webp.mjs";
import { many } from "../sources.mjs";

/* ---- Lossless WebP ---- */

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
    const empty = chunk("VP8L", bits.bytes()), first = Math.floor((4096 + count * w * h / 1024) / (w * h / 16));
    return riff(vp8x(flags.animation, w, h), anim(), ...many(count, i => anmf([0, 0, w, h], 20, 0, i < first ? again : i < first + more ? kept : empty)));
}

/* ---- PNG ---- */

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

/* ---- GIF ---- */

const u16 = (...values) => values.flatMap(n => [n & 255, n >> 8]), palette = Buffer.from(many(768, i => i * 7 & 255));
const gifFile = (w, h, ...content) => Buffer.concat([Buffer.from("GIF89a"), Buffer.from([...u16(w, h), 0xf7, 0, 0]), palette, ...content, Buffer.of(0x3b)]);

// A picture where the table starts again before each pixel. Codes have three bits: 4 starts again, and 5 is the end.
export function clearedPixels(side) {
    const four = Buffer.alloc(3);
    four.writeUIntLE([4, 0, 4, 1, 4, 2, 4, 3].reduceRight((all, code) => all << 3 | code), 0, 3);
    const data = Buffer.concat([...Array(side * side / 4).fill(four), Buffer.of(5)]);
    const parts = many(Math.ceil(data.length / 255), i => data.subarray(255 * i, 255 * i + 255)).flatMap(part => [Buffer.of(part.length), part]);
    return gifFile(side, side, Buffer.from([0x2c, ...u16(0, 0, side, side), 0, 2]), ...parts, Buffer.of(0));
}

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
function tiffFile(data, tags) {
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

// Two columns of tiles with 16 × 16 gray pixels, and this many bytes of tables that all of them share
export function sharedTables(tiles, size) {
    const one = segment(0xc4, 0, 1, ...Array(15).fill(0), 0), tables = Buffer.concat([Buffer.of(255, 0xd8), segment(0xdb, 0, ...Array(64).fill(1)),
        ...many(Math.ceil(size / one.length), () => one), segment(0xc4, 0x10, 1, ...Array(15).fill(0), 0), Buffer.of(255, 0xd9)]);
    const tile = Buffer.concat([Buffer.of(255, 0xd8), segment(0xc0, 8, 0, 16, 0, 16, 1, 1, 0x11, 0), segment(0xda, 1, 1, 0, 0, 63, 0), Buffer.of(0, 255, 0xd9)]);
    return tiffFile(Buffer.concat(many(tiles, () => tile)), [[256, 32], [257, 8 * tiles], [258, 8], [259, 7], [262, 1], [277, 1], [322, 16], [323, 16],
        [324, ...many(tiles, i => 8 + i * tile.length)], [325, ...Array(tiles).fill(tile.length)], [347, tables]]);
}

// A black gray picture of whole blocks with a restart marker behind each of them
export function restarts(side) {
    const count = (side / 8) ** 2, sides = [side >> 8, side & 255, side >> 8, side & 255], one = kind => segment(0xc4, kind, 1, ...Array(15).fill(0), 0);
    return Buffer.concat([Buffer.of(255, 0xd8), segment(0xdb, 0, ...Array(64).fill(1)), segment(0xc0, 8, ...sides, 1, 1, 0x11, 0), one(0), one(0x10),
        segment(0xdd, 0, 1), segment(0xda, 1, 1, 0, 0, 63, 0), Buffer.from(many(count, i => [0x3f, 255, i + 1 < count ? 0xd0 + i % 8 : 0xd9]).flat())]);
}
