// A lossless WebP file has exactly the pixels of the picture, as libwebp reads it. These drawings have hundreds of colors, some of
// them again in the next row, or two halves with nothing in common. So the file needs a cache of colors, copies from the row above,
// several groups of codes, and codes for hundreds of values that all occur about as often. The small pictures of other tests
// don't need any of this.
import assert from "node:assert/strict";
import { test } from "node:test";
import sharp from "sharp";
import { convert } from "kotsubu";
import { random } from "./screens.mjs";

/** Pixels with colors from a table, `again` percent of them like the one above. The right half can be stripes on white instead. */
function drawing({ w, h, colors, run = 1, again, halves }) {
    const some = random(1), table = Array.from({ length: colors }, () => [some(256), some(256), some(256)]), pixels = Buffer.alloc(3 * w * h);
    let color = table[0], left = 0;
    for (let y = 0; y < h; y++)
        for (let x = 0; x < w; x++) {
            const at = 3 * (y * w + x);
            if (halves && x >= w / 2) {
                pixels.set(x + y & 8 ? [255, 255, 255] : [0, (y >> 3) * 5 & 255, 0], at);
                continue;
            }
            if (left-- <= 0) {
                color = table[some(colors)];
                left = some(run);
            }
            if (y && some(100) < again) pixels.copyWithin(at, at - 3 * w, at - 3 * w + 3);
            else pixels.set(color, at);
        }
    return pixels;
}

const small = { w: 96, h: 64 }, drawings = {
    "colors that come back in the next row": [300, 600, 1000, 2000].map(colors => ({ ...small, colors, again: 60 })),
    "two different halves": [[300, 6, 0], [300, 6, 60], [600, 1, 90], [600, 6, 0], [600, 6, 60], [1000, 1, 0]].map(([colors, run, again]) => ({ ...small, colors, run, again, halves: true })),
    "a thousand colors that occur about as often": [false, true].map(halves => ({ w: 240, h: 160, colors: 1000, again: 0, halves })),
};
for (const [name, all] of Object.entries(drawings)) test(`${name} stay exactly the same`, async () => {
    for (const kind of all) {
        const { w: width, h: height } = kind, pixels = drawing(kind), png = await sharp(pixels, { raw: { width, height, channels: 3 } }).png({ compressionLevel: 1 }).toBuffer();
        const { data } = await convert(png, { format: "webp", quality: 100 });
        assert(pixels.equals(await sharp(Buffer.from(data)).removeAlpha().raw().toBuffer()), JSON.stringify(kind));
    }
});

// libwebp gives transparent pixels as transparent black, no matter what color they had.
test("a picture with a single transparent pixel keeps it", async () => {
    for (const [width, height] of [[17, 17], [256, 128], [512, 64]])
        for (const colors of [1, 512])
            for (const place of [0, 1, width - 1, width, width * height - 1]) {
                const pixels = Buffer.alloc(4 * width * height);
                for (let i = 0; i < width * height; i++) pixels.writeUInt32LE(0xff000000 + i % colors, 4 * i);
                pixels.fill(0, 4 * place, 4 * place + 4);
                const png = await sharp(pixels, { raw: { width, height, channels: 4 } }).png({ compressionLevel: 1 }).toBuffer();
                const { data } = await convert(png, { format: "webp", quality: 100 });
                const back = await sharp(Buffer.from(data)).ensureAlpha().raw().toBuffer();
                // Nobody sees its color, so it can have another one.
                back.fill(0, 4 * place, 4 * place + 3);
                assert(pixels.equals(back), `pixel ${place} of ${width} × ${height} with ${colors} colors`);
            }
});
