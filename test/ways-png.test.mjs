// native/proofs/ways-png.mjs counts which ways of writing PNG files need. It reads the files with a reader of its own. Here are
// streams and pictures that need a certain way, so a wrong reader or a wrong name would be noticed.
import assert from "node:assert/strict";
import { test } from "node:test";
import { constants, deflateSync, inflateSync } from "node:zlib";
import sharp from "sharp";
import { convert } from "kotsubu";
import { readPng, readStream, waysOf } from "../native/proofs/ways-png.mjs";
import { random } from "./screens.mjs";

const some = random(1), text = Buffer.from(Array.from({ length: 5000 }, (_, i) => i % 700 < 400 ? i * i >> 6 & 31 : some(256)));
const same = Buffer.alloc(1000, 7);
for (const [kind, bytes, options] of [["stored", text, { level: 0 }], ["fixed codes", text, { strategy: constants.Z_FIXED }], ["own codes", text, { level: 9 }],
    ["own codes", text, { strategy: constants.Z_HUFFMAN_ONLY }], ["fixed codes", same, {}]]) test(`zlib: ${kind}, ${JSON.stringify(options)}`, () => {
    const data = deflateSync(bytes, options), read = readStream(data), sum = name => read.blocks.reduce((s, b) => s + b[name], 0);
    assert.deepEqual(Buffer.from(read.bytes), bytes);
    assert.equal(read.end, data.length);
    assert.deepEqual([...new Set(read.blocks.map(b => b.kind))], [kind]);
    assert.equal(sum("literals") + sum("copied"), bytes.length);
    assert.equal(sum("matches") > 0, kind !== "stored" && options.strategy !== constants.Z_HUFFMAN_ONLY);
    // One byte, and then matches of at most 258 bytes that repeat it, one behind the other
    if (bytes === same) assert.deepEqual([sum("matches"), sum("own"), sum("after")], [4, 4, 3]);
});

const w = 120, h = 80, table = Array.from({ length: 200 }, () => [some(256), some(256), some(256), 255]);
const soft = (x, y) => [x * 2 + some(4), y * 3 + some(4), x + y + some(4), 255];
const pictures = {
    "noise": [{ colors: "RGB" }, () => [some(256), some(256), some(256), 255]],
    "noise, also in alpha": [{ colors: "RGBA" }, () => [some(256), some(256), some(256), some(255)]],
    "noise in gray": [{ colors: "gray" }, () => { const g = some(256); return [g, g, g, 255]; }],
    "two colors anywhere": [{ colors: "table, 1 bits", filters: "none" }, () => table[some(2)]],
    "four colors in a pattern": [{ colors: "table, 2 bits", filters: "none" }, (x, y) => table[(x * x + y * y >> 5) % 4]],
    "200 colors": [{ colors: "table, 8 bits", filters: "none" }, () => table[some(200)]],
    "a soft picture": [{ colors: "RGB", filters: "several" }, soft],
};
for (const [name, [wanted, color]] of Object.entries(pictures)) test(name, async () => {
    const pixels = Buffer.from(Array.from({ length: w * h }, (_, i) => color(i % w, Math.floor(i / w))).flat());
    const png = await sharp(pixels, { raw: { width: w, height: h, channels: 4 } }).png({ compressionLevel: 1 }).toBuffer();
    const file = Buffer.from((await convert(png, { format: "png" })).data), read = readPng(file), ways = waysOf(read), at = file.indexOf("IDAT");
    assert.deepEqual([read.w, read.h, read.exact, read.chunks], [w, h, true, 1]);
    assert.equal(read.filters.reduce((a, b) => a + b), h, "each row has a filter");
    assert.equal(read.blocks.reduce((s, b) => s + b.literals + b.copied, 0), read.raw);
    assert.deepEqual(Object.fromEntries(Object.keys(wanted).map(part => [part, ways[part]])), wanted);
    const { data } = await sharp(file).ensureAlpha().raw().toBuffer({ resolveWithObject: true }), stream = file.subarray(at + 4, at + 4 + file.readUInt32BE(at - 4));
    assert.deepEqual(Buffer.from(readStream(stream).bytes), inflateSync(stream));
    assert.deepEqual(data, pixels);
});
