// A TIFF file with the data of a JPEG file gets the same result as that file, to the last byte, whatever the options are. One reader
// takes both, but what it says about the picture goes through a copy, and some of that decides how the picture is written.
import assert from "node:assert/strict";
import { test } from "node:test";
import sharp from "sharp";
import { convert as convertGiven } from "kotsubu";
import { tiff } from "./inputs.mjs";
import { wide } from "../native/test/wide.mjs";
const convert = wide(convertGiven);

const w = 320, h = 200;
// Strong colors next to each other, which `colors: "fine"` reads again if they are mixed, and soft ones
const drawings = {
    "strong colors": (x, y) => [[255, 0, 0], [0, 0, 255], [0, 255, 0]][(Math.floor(x / 7) + Math.floor(y / 9)) % 3],
    "soft colors": (x, y) => [0, 40, 80].map(c => Math.round(128 + 60 * Math.sin((x + c) / 23) * Math.cos(y / 31))),
};
const samplings = { "4:2:0": [2, 2], "4:4:4": [1, 1] };

/** A JPEG file, and the TIFF file that has nothing else in its only strip */
async function both(color, sampling) {
    const pixels = Buffer.alloc(3 * w * h);
    for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) pixels.set(color(x, y), 3 * (y * w + x));
    const jpeg = await sharp(pixels, { raw: { width: w, height: h, channels: 3 } }).jpeg({ quality: 92, chromaSubsampling: sampling }).toBuffer();
    return [jpeg, tiff({ 256: w, 257: h, 258: [8, 8, 8], 259: 7, 262: 6, 273: 8, 277: 3, 278: h, 279: jpeg.length, 530: samplings[sampling] }, jpeg)];
}

for (const [name, color] of Object.entries(drawings)) for (const sampling of Object.keys(samplings)) {
    test(`a TIFF file with JPEG data looks like the JPEG file: ${name}, ${sampling}`, async () => {
        const files = await both(color, sampling), different = [], seen = new Map();
        for (const format of ["webp", "jpeg", "png"]) for (const width of [w, 100]) {
            for (const colors of ["auto", "simple", "fine"]) for (const effort of ["fast", "balanced", "small"]) {
                // Only a JPEG file tells that it has losses already, and quality "auto" looks at that.
                const [one, other] = await Promise.all(files.map(file => convert(file, { format, width, colors, effort, quality: 90 })));
                if (!Buffer.from(one.data).equals(Buffer.from(other.data))) different.push(`${format}, ${width} pixels, colors ${colors}, effort ${effort}: ${one.data.length} and ${other.data.length} bytes`);
                seen.set(`${format} ${width} ${colors} ${effort}`, Buffer.from(one.data).toString("latin1"));
            }
        }
        assert.deepEqual(different, []);
        // Otherwise, this would say nothing about the way that reads a file again.
        if (name === "strong colors" && sampling === "4:2:0") assert.notEqual(seen.get("webp 100 fine balanced"), seen.get("webp 100 auto balanced"));
    });
}
