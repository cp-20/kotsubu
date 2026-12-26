// The colors on the screen after each frame of a WebP file, as libwebp shows them.
import assert from "node:assert/strict";
import { convert } from "../../../dist/lite-node.mjs";
import { bySharp } from "./programs.mjs";
import { chance, many, pngFile, webpFrames } from "./sources.mjs";

// Changing only the RGB of transparent pixels must not turn a drawing into a photo.
// The thin blue and yellow stripes would share their colors in a lossy picture.
async function drawing(count, quality) {
    const w = 31, h = 25, { noise } = chance(17);
    const frames = many(count, k => {
        const pixels = Buffer.alloc(4 * w * h);
        for (let y = 5; y < 20; y++)
            for (let x = 7 + k; x < 23 + k; x++)
                pixels.set(x & 1 ? [3, 33, 246, 255] : [245, 227, 27, 255], 4 * (y * w + x));
        return { w, h, x: 0, y: 0, pixels, delay: 1, unit: 10, gone: 0, blend: 0 };
    });
    let clean;
    for (const hidden of [false, true]) {
        if (hidden) for (const { pixels } of frames)
            for (let i = 0; i < pixels.length; i += 4)
                if (!pixels[i + 3]) pixels.set(noise(3), i);
        const file = pngFile({ w, h, frames, plays: 1 });
        const { data } = await convert(file, { quality });
        // A still is packed by palette index. Noise under the drawing must not
        // exhaust that palette and force the encoder to store every color.
        if (!hidden) clean = data;
        else if (count === 1 && quality < 100) assert.deepEqual(data, clean);
        const [shown] = await bySharp([data]);
        assert.equal(shown.screens.length, count);
        assert(webpFrames(Buffer.from(data), w, h).every(f => !f.lossy), `Q${quality}, ${count} frames, hidden colors ${hidden}`);
        shown.screens.forEach((screen, k) => {
            const want = frames[k].pixels;
            for (let i = 0; i < screen.length; i++)
                if (i % 4 === 3 || want[i | 3]) assert.equal(screen[i], want[i], `Q${quality}, frame ${k}, byte ${i}`);
        });
    }
}
for (const count of [1, 3]) for (const quality of [90, 99, 100]) await drawing(count, quality);

// With more than 32 colors, runs of equal pixels can decide how to
// shrink a drawing. A different filter can then change the palette.
async function shrinkDrawing(w, width, colors, step, top) {
    const h = w, { noise } = chance(3634);
    const pixels = Buffer.alloc(4 * w * h);
    for (let y = top; y < h - top; y++)
        for (let x = w / 4; x < 3 * w / 4; x++) {
            const c = (x + step * y) % colors;
            pixels.set([c & 1 ? 255 : 0, c * 7 % 256, c & 1 ? 0 : 255, 255], 4 * (y * w + x));
        }
    const draw = async () => {
        const file = pngFile({ w, h, frames: [{ w, h, x: 0, y: 0, pixels, delay: 1, unit: 10, gone: 0, blend: 0 }], plays: 1 });
        return (await convert(file, { width, quality: 90 })).data;
    };
    const clean = await draw();
    for (let i = 0; i < pixels.length; i += 4)
        if (!pixels[i + 3]) pixels.set(noise(3), i);
    const noisy = await draw();
    assert.equal(webpFrames(Buffer.from(noisy), width, width)[0].lossy, false);
    assert.deepEqual(noisy, clean);
}
await shrinkDrawing(128, 64, 40, 8, 40);
// When the filter is the same, rounding the sums of opaque colors in
// a partly transparent row can also push the palette over the limit.
await shrinkDrawing(64, 62, 3, 0, 16);
console.log("WebP drawings keep their visible colors");
