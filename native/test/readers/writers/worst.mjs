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
