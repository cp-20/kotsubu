// native/proofs/ways.mjs counts for docs/proofs.md which files only have ways of writing with a proof. It reads the files with a reader
// of its own. Here are pictures that need a certain way, so a wrong reader or a wrong name would be noticed.
import assert from "node:assert/strict";
import { test } from "node:test";
import sharp from "sharp";
import { convert } from "kotsubu";
import { readWays, waysOf } from "../native/proofs/ways.mjs";
import { random } from "./screens.mjs";

const w = 120, h = 80, some = random(1), table = Array.from({ length: 2000 }, () => (some(2 ** 24) | 0xff000000) >>> 0);
/** The lossless data of a file with these pixels, as numbers with alpha, red, green and blue */
async function written(color) {
    const pixels = Buffer.alloc(4 * w * h), before = [];
    for (let i = 0; i < w * h; i++) {
        const c = before[i] = color(i % w, Math.floor(i / w), before, i);
        pixels.set([c >>> 16 & 255, c >>> 8 & 255, c & 255, c >>> 24], 4 * i);
    }
    const png = await sharp(pixels, { raw: { width: w, height: h, channels: 4 } }).png({ compressionLevel: 1 }).toBuffer();
    const { data } = await convert(png, { format: "webp", quality: 100 }), file = Buffer.from(data), at = file.indexOf("VP8L");
    return file.subarray(at + 8, at + 8 + file.readUInt32LE(at + 4));
}

// The first way, and others that a good file can't lack. Which more it has is up to the writer. Noise in all four bytes gets no
// shorter, so only the way that always fits is left for it.
const color = () => table[some(2000)], pictures = {
    "noise, also in alpha": [["the simple way"], () => (some(2 ** 24) + (1 + some(255)) * 2 ** 24) >>> 0],
    "four colors in a pattern": [["a table of up to 16 colors", "copies"], (x, y) => table[(x * x + y * y >> 5) % 4]],
    "four colors anywhere": [["a table of up to 16 colors"], () => table[some(4)]],
    "200 colors, most of them from the row above": [["a table of more colors", "copies"], (x, y, before, i) => y && some(100) < 80 ? before[i - w] : table[some(200)]],
    "2000 colors, some of them from the row above": [["colors as they are", "copies", "the cache"], (x, y, before, i) => y && some(100) < 60 ? before[i - w] : color()],
    "a soft picture": [["predictions"], (x, y) => (0xff000000 | (x * 2 + some(4)) << 16 | (y * 3 + some(4)) << 8 | x + y + some(4)) >>> 0],
};
for (const [name, [wanted, value]] of Object.entries(pictures)) test(name, async () => {
    const data = await written(value), read = readWays(data), ways = waysOf(read);
    assert.deepEqual([read.w, read.h], [w, h]);
    assert.equal(read.bytes, data.length, "the last pixel is at the end of the data");
    assert.equal(ways[0], wanted[0]);
    assert.deepEqual(wanted.filter(way => !ways.includes(way)), [], `these are missing in: ${ways.join(", ")}`);
    // Only this way has a proof for the whole file, so it must not have any other name.
    if (wanted[0] === "the simple way") assert.deepEqual(ways, wanted);
});
