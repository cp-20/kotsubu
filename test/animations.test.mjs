// The screens of random animations stay right. An encoder leaves out what it takes for unchanged, so a mistake
// would show old pixels.
import assert from "node:assert/strict";
import { test } from "node:test";
import { convert } from "kotsubu";
import { apngOf } from "./inputs.mjs";
import { gifOf, gifScreens, pngScreens, random, randomGif } from "./screens.mjs";

const screens = async (file, options) => pngScreens((await convert(file, { format: "png", ...options })).data);

// The brightness of a pixel. A lossy file has fewer colors, and can change them where they meet others.
const light = (data, at) => 0.299 * data[at] + 0.587 * data[at + 1] + 0.114 * data[at + 2];

// Groups of 4 × 2 pixels must be close on average, because old ones have other colors. Transparent pixels must be
// exactly the same.
function compare(shown, wanted, w, name) {
    assert.equal(shown.length, wanted.length, name);
    shown.forEach((screen, k) => {
        const want = wanted[k], h = want.length / 4 / w;
        assert.equal(screen.length, want.length, name);
        for (let top = 0; top < h; top += 2)
            for (let left = 0; left < w; left += 4) {
                let n = 0, sum = 0;
                for (let y = top; y < Math.min(top + 2, h); y++)
                    for (let x = left; x < Math.min(left + 4, w); x++) {
                        const at = 4 * (y * w + x);
                        assert(Math.abs(screen[at + 3] - want[at + 3]) < 2, `${name}: alpha of ${x}, ${y} in screen ${k} is ${screen[at + 3]}, not ${want[at + 3]}`);
                        if (want[at + 3] < 255) continue;
                        n++;
                        sum += light(screen, at) - light(want, at);
                    }
                const off = n === 8 ? Math.abs(sum) / n : 0;
                assert(off < 25, `${name}: the pixels at ${left}, ${top} of screen ${k} are off by ${off.toFixed(1)}`);
            }
    });
}

const part = (from, to) => test(`random animations ${from} to ${to}`, async () => {
    for (let seed = from; seed < to; seed++) {
        const some = random(seed), { w, h, colors, frames } = randomGif(some), file = gifOf(w, h, colors, frames), exact = gifScreens(w, h, colors, frames);
        const name = `seed ${seed}, ${w} × ${h}`;
        const lossless = await screens((await convert(file, { quality: 100 })).data);
        assert(lossless.every((x, k) => x.equals(exact[k])), `${name}: a lossless screen is wrong`);
        // At a high quality, but not without losses
        compare(await screens((await convert(file, { quality: 89 })).data), exact, w, name);
        // The same screens in other files, of which only the rectangles say what changes
        const copy = Buffer.from((await convert(file, { quality: seed % 2 ? 100 : 89, format: seed % 2 ? "webp" : "png" })).data);
        compare(await screens((await convert(copy, { quality: 89 })).data), exact, w, `${name}, from another format`);
        const width = 1 + some(w), reduced = await screens(file, { width });
        // Pixels of other files can be partly transparent, so they are reduced in another way.
        compare(await screens((await convert(copy, { quality: 89, width })).data), await screens(copy, { width }), width, `${name}, from another format, ${width} pixels wide`);
        compare(await screens((await convert(file, { quality: 89, width })).data), reduced, width, `${name}, ${width} pixels wide`);
    }
});
for (let i = 0; i < 6; i++) part(1 + 50 * i, 51 + 50 * i);

// Two small changes in opposite corners, once as a GIF file and once as the same frames in others
test("a lossy animation only codes what changed", async () => {
    const some = random(7), w = 240, h = 160, colors = Array.from({ length: 64 }, () => [some(256), some(256), some(256)]);
    const first = Uint8Array.from({ length: w * h }, () => some(64)), frames = [{ x: 0, y: 0, w, h, indices: first, gone: 1, delay: 10 }];
    for (let k = 0; k < 8; k++) {
        const indices = Uint8Array.from(frames.at(-1).indices);
        for (const at of [0, w * h - 4]) indices.fill(k, at, at + 4);
        frames.push({ x: 0, y: 0, w, h, indices, gone: 1, delay: 10 });
    }
    const file = gifOf(w, h, colors, frames), sizes = {};
    for (const [name, source] of [["gif", file], ["webp", (await convert(file, { quality: 100 })).data], ["png", (await convert(file, { format: "png" })).data]])
        for (const width of [w, 100]) sizes[`${name} ${width}`] = (await convert(Buffer.from(source), { quality: 80, width })).data.length;
    for (const width of [w, 100]) for (const name of ["webp", "png"])
        assert(sizes[`${name} ${width}`] < 1.2 * sizes[`gif ${width}`], JSON.stringify(sizes));
});

// Where each frame of a WebP file is, and how it's stored
function storedFrames(data) {
    const out = Buffer.from(data), frames = [];
    for (let i = 12; i < out.length; i += 8 + out.readUInt32LE(i + 4) + 1 & ~1)
        if (out.toString("latin1", i, i + 4) === "ANMF") frames.push([2 * out.readUIntLE(i + 8, 3), 2 * out.readUIntLE(i + 11, 3), out.readUIntLE(i + 14, 3) + 1, out.readUIntLE(i + 17, 3) + 1, out.toString("latin1", i + 24, i + 28)]);
    return frames;
}

test("a small change of a lossy picture with transparent pixels never becomes a whole one", async () => {
    const [w, h] = [160, 120], some = random(5);
    // Colors that change from pixel to pixel. Some pixels are transparent, also in what changes.
    const rows = (a, b) => Buffer.concat(Array.from({ length: b }, () => Buffer.from([0, ...Array.from({ length: a }, () => some(5) ? [some(256), some(256), some(256), 255] : [0, 0, 0, 0]).flat()])));
    const frame = (x, y, a, b) => ({ x, y, w: a, h: b, rows: rows(a, b), delay: 1, unit: 10, gone: 0, blend: 0 });
    const file = apngOf(w, h, { frames: [frame(0, 0, w, h), frame(31, 21, 40, 31), frame(3, 5, 1, 1), frame(20, 10, 120, 100)] });
    const { data } = await convert(file, { format: "webp", quality: 80 }), frames = storedFrames(data);
    // The small ones are exact. Then the colors at their edges can't mix with those around them.
    assert.deepEqual(frames.slice(1, 3), [[30, 20, 41, 32, "VP8L"], [2, 4, 2, 2, "VP8L"]]);
    assert.deepEqual(frames[3].slice(0, 4), [0, 0, w, h]);
    const [shown, wanted] = await Promise.all([screens(data), screens(file)]);
    for (const [k, x, y, a, b] of [[1, 31, 21, 40, 31], [2, 3, 5, 1, 1]]) for (let line = y; line < y + b; line++) {
        const at = 4 * (line * w + x);
        assert.deepEqual(shown[k].subarray(at, at + 4 * a), wanted[k].subarray(at, at + 4 * a));
    }
});

test("a frame without losses doesn't repeat an earlier one with losses", async () => {
    // Small enough that webp.c still has a copy of the second frame when the last one comes
    const [w, h] = [112, 88], [x, y, a, b] = [38, 28, 44, 36], some = random(6), gray = [128, 128, 128, 255];
    const noise = () => [some(256), some(256), some(256), 255];
    const rows = (a, b, color) => Buffer.concat(Array.from({ length: b }, (_, y) => Buffer.from([0, ...Array.from({ length: a }, (_, x) => color(x, y)).flat()])));
    const frame = (x, y, w, h, rows) => ({ x, y, w, h, rows, delay: 1, unit: 10, gone: 0, blend: 0 });
    // Noise with a gray edge, first in a gray picture and then between transparent pixels
    const block = frame(x, y, a, b, rows(a, b, (x, y) => x >= 2 && x < a - 2 && y >= 2 && y < b - 2 ? noise() : gray));
    const file = apngOf(w, h, { frames: [frame(0, 0, w, h, rows(w, h, () => gray)), block, frame(0, 0, w, h, rows(w, h, () => some(5) ? noise() : [0, 0, 0, 0])), block] });
    const { data } = await convert(file, { format: "webp", quality: 80 }), frames = storedFrames(data);
    // Both have the same rectangle and the same pixels.
    assert.deepEqual([frames[1], frames[3]], [[x, y, a, b, "VP8 "], [x, y, a, b, "VP8L"]]);
    const [shown, wanted] = await Promise.all([screens(data), screens(file)]);
    for (let line = y; line < y + b; line++) {
        const at = 4 * (line * w + x);
        assert.deepEqual(shown[3].subarray(at, at + 4 * a), wanted[3].subarray(at, at + 4 * a));
    }
});
