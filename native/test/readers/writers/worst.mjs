// Valid files that take as long as possible to read, compared with their size and their pixels
import { Bits, chunk, Code, normal, only, riff } from "./webp.mjs";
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
