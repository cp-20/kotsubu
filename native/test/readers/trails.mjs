// The colors on the screen after each frame of a WebP file, as libwebp shows them.
import assert from "node:assert/strict";
import { convert } from "../../../dist/lite-node.mjs";
import { bySharp, fromPlanes, levels, oursMoving } from "./programs.mjs";
import { chance, gifFile, many, pngFile, webpFile, webpFrames } from "./sources.mjs";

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

// A still picture has the same file whatever is under its transparent pixels: the choice between both kinds
// of files, and each of them, only depend on what somebody sees. Hidden colors can be anywhere, or only in
// the last row, which the choice leaves out in larger pictures.
async function sameFile(name, w, h, color) {
    const files = many(4, hidden => {
        const pixels = Buffer.alloc(4 * w * h), { noise } = chance(17);
        for (let y = 0; y < h; y++)
            for (let x = 0; x < w; x++) {
                const shown = color(x, y), i = 4 * (y * w + x);
                if (shown) pixels.set(shown, i);
                else if (hidden && (hidden < 3 || y === h - 1)) pixels.set(hidden === 2 ? [200, 100, 50] : noise(3), i);
            }
        return pngFile({ w, h, frames: [{ w, h, pixels }] });
    });
    for (const quality of [50, 80, 89, 90, 99]) {
        const [clean, ...others] = await Promise.all(files.map(async file => (await convert(file, { quality })).data));
        for (const data of others) assert.deepEqual(data, clean, `${name}, ${w} x ${h}, Q${quality}: colors of transparent pixels change the file`);
    }
}
for (const [w, h] of [[31, 25], [128, 128]]) for (const colors of [2, 64, 80, 1000]) for (const soft of [false, true])
    await sameFile(`${colors} colors, soft edges ${soft}`, w, h, (x, y) => {
        const left = x - (w >> 2), top = y - (h >> 2), c = (left + 5 * top) % colors;
        return left >= 0 && left < w >> 1 && top >= 0 && top < h >> 1 &&
            [37 * c & 255, c & 1 ? 33 + 40 * (c >> 8) : 227 - c & 255, 101 * c & 255, soft && !(left && top) ? 128 : 255];
    });
// Flat squares with too many colors for a table
await sameFile("squares", 320, 320, (x, y) => y >= 20 && y <= 230 && [7 * (x >> 3) & 255, y >> 3, (x >> 3) * (y >> 3) & 255, 255]);

// Each frame has the smaller one of both ways, whatever the first one looks like. It can be blank, or have
// a pixel with alpha 1, or so many colors that a table for them has no place for transparency.
for (const colors of [0, 1, 63, 64]) for (const hidden of [false, true]) {
    const w = 24, h = 22;
    const frames = many(2, k => {
        const pixels = Buffer.alloc(4 * w * h);
        const n = k ? 32 : colors;
        for (let i = 0; i < w * h; i++) {
            if (n && i < 256) {
                const c = i % n;
                pixels.set([c, 200 - c, 3 * c, c ? 255 : 1], 4 * i);
            }
            else if (hidden) pixels.set([i & 1, 45, 178], 4 * i);
        }
        return { w, h, x: 0, y: 0, pixels, delay: 1, unit: 10, gone: 0, blend: 0 };
    });
    const [some, exact] = await Promise.all([90, 100].map(async quality => webpFrames(Buffer.from((await convert(pngFile({ w, h, frames, plays: 1 }), { quality })).data), w, h)));
    assert(exact.every(f => !f.lossy));
    some.forEach((f, k) => assert(f.file.length <= exact[k].file.length, `${colors} colors, frame ${k}: ${f.file.length} bytes, but ${exact[k].file.length} without losses`));
}

// An animation has the same file whatever is under its transparent pixels, also if that changes from frame to frame: for APNG and
// WebP sources, frames that replace the last one or are drawn above it, results of the same size and smaller or turned ones.
async function sameMovie(name, w, h, count, colorAt, { width = w, orientation = 1, qualities = [50, 80, 90, 99] } = {}) {
    for (const blend of [0, 1]) {
        const all = many(4, hidden => many(count, k => {
            const pixels = Buffer.alloc(4 * w * h), { noise } = chance(hidden === 1 ? 17 : 17 + k);
            for (let i = 0; i < w * h; i++) {
                const color = colorAt(i % w, Math.floor(i / w), k);
                if (color) pixels.set(color, 4 * i);
                // The first hidden colors stay the same, the others are different ones in each frame or only in the last one.
                else if (hidden && (hidden < 3 || k === count - 1)) pixels.set(noise(3), 4 * i);
            }
            return { w, h, x: 0, y: 0, pixels, delay: 1, unit: 10, gone: 0, blend };
        }));
        const asWebp = async frames => webpFile({ w, h, plays: 1, frames: await Promise.all(frames.map(async f => ({ ...f, file: Buffer.from((await convert(pngFile({ w, h, frames: [f] }), { quality: 100 })).data) }))) });
        const kinds = { APNG: all.map(frames => pngFile({ w, h, frames, plays: 1, orientation })), ...orientation === 1 && { WebP: await Promise.all(all.map(asWebp)) } };
        for (const [kind, files] of Object.entries(kinds)) {
            assert.equal(new Set(files.map(file => file.toString("latin1"))).size, 4, `${name}: the ${kind} sources should have different hidden colors`);
            for (const quality of qualities) {
                const [clean, ...others] = await Promise.all(files.map(async file => (await convert(file, { quality, width })).data));
                for (const data of others) assert.deepEqual(data, clean, `${name}, ${kind}, blend ${blend}, ${width} px, Q${quality}: colors of transparent pixels change the animation`);
            }
        }
    }
}
// A drawing with some translucent edges moves by a column.
const moving = (w, h, colors) => (x, y, k) => {
    const left = x - k - (w >> 2), top = y - (h >> 2), c = (left + 5 * top) % colors;
    return left >= 0 && left < w >> 1 && top >= 0 && top < h >> 1 && [37 * c & 255, c & 1 ? 33 + 40 * (c >> 8) : 227 - c & 255, 101 * c & 255, left && top ? 255 : 128];
};
for (const [w, h] of [[31, 25], [96, 64]]) for (const colors of [2, 80, 1000]) {
    await sameMovie(`${colors} colors`, w, h, 3, moving(w, h, colors));
    await sameMovie(`${colors} colors, smaller`, w, h, 3, moving(w, h, colors), { width: w >> 1 });
    await sameMovie(`${colors} colors, turned`, w, h, 3, moving(w, h, colors), { width: h, orientation: 6, qualities: [80, 90] });
}
// Every other column is transparent, and nothing changes. A lossy second frame would change all of the thin stripes.
await sameMovie("stripes", 16, 16, 2, (x, y) => x & 1 && (y & 1 ? [245, 227, 27, 255] : [4, 33, 246, 255]));
await sameMovie("many colors in stripes", 16, 16, 2, (x, y) => {
    const c = (x + 5 * y) % 64;
    return x & 1 && (c & 1 ? [3 + c, 33, 246, 255] : [245, 227 - c, 27, 255]);
});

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

// A decoder mixes the color of each 2 × 2 group with those next to it. Do this to
// the whole source, so that an edge can blur where it is, but not where it was.
function expected({ w, h, pixels }) {
    const columns = Math.ceil(w / 2), n = columns * Math.ceil(h / 2);
    const samples = new Float64Array(w * h + 2 * n);
    samples.fill(128, w * h);
    for (let y = 0; y < h; y++)
        for (let x = 0; x < w; x++) {
            const i = w * y + x, j = w * h + columns * (y >> 1) + (x >> 1);
            const [r, g, b] = pixels.subarray(4 * i, 4 * i + 3);
            const light = 0.299 * r + 0.587 * g + 0.114 * b;
            const area = Math.min(2, w - (x & ~1)) * Math.min(2, h - (y & ~1));
            samples[i] = light;
            samples[j] += (b - light) / (1.772 * area);
            samples[j + n] += (r - light) / (1.402 * area);
        }
    return fromPlanes(samples, w, h, { across: 2, down: 2, matrix: 6, smooth: true }, levels(8, true));
}

// Distant changes put the old outline inside a large rectangle. A GIF can keep
// entire squares there. A single change puts it just outside the rectangle.
// A cut between stripes must not replace a neighbor with the color of the edge.
const { some, one } = chance(9043);
let mixed = 0;
for (let trial = 0; trial < 32; trial++) {
    const w = 76 + some(7), h = 65 + some(7), quality = trial < 8 || trial > 15 ? 89 : 95, colorful = trial < 16;
    const stripe = trial % 2 ? (trial & 4 ? 4 : 2) : 0;
    const frames = many(9, k => {
        const pixels = Buffer.alloc(4 * w * h), side = one([1, 2, 15, 16, 17, 24]);
        const left = some(w - side + 1), top = some(h - side + 1);
        const color = one([[0, 0, 255], [240, 20, 12], [10, 232, 72]]);
        for (let y = 0; y < h; y++)
            for (let x = 0; x < w; x++) {
                const square = x >= left && x < left + side && y >= top && y < top + side;
                const corner = k % 3 === 1 && x >= w - 4 && y >= h - 5;
                const across = trial & 2 ? x : y;
                const background = stripe ? (across & stripe ? [235, 180, 50] : [25, 90, 204]) : [128, 128, 128];
                const rgb = k % 3 !== 2 && (square || corner) ? color : background;
                // The GIF reader passes planes at Q89 if there are more than 64 colors, and otherwise
                // pixels. At Q95, the encoder only uses VP8 for so many.
                pixels.set(colorful && !y ? [60 + x, 60 + x, 60 + x, 255] : [...rgb, 255], 4 * (y * w + x));
            }
        return { w, h, x: 0, y: 0, pixels, delay: 1, unit: 10, gone: 0, blend: 0 };
    });
    const source = { w, h, frames, plays: 1, shared: true };
    const want = frames.map(expected);
    for (const [kind, file] of [["GIF", gifFile(source)], ["APNG", pngFile(source)]]) {
        // The same changes without subsampling must be exact.
        const [exact] = await oursMoving([file]);
        assert.deepEqual(exact.screens, frames.map(f => f.pixels));
        const { data } = await convert(file, { quality });
        const [shown] = await bySharp([data]);
        assert.deepEqual([shown.w, shown.h, shown.screens.length], [w, h, frames.length]);
        const kinds = webpFrames(Buffer.from(data), w, h).map(f => f.lossy);
        assert(kind !== "GIF" || quality === 95 || kinds.every(Boolean) === colorful);
        mixed += kinds.includes(true) && kinds.includes(false);
        shown.screens.forEach((screen, k) => {
            let peak = 0, at;
            screen.forEach((v, i) => {
                if (i % 4 === 3) return assert.equal(v, 255);
                // A frame without losses has the colors of the source, which don't blur.
                const error = Math.min(Math.abs(v - want[k][i >> 2][i % 4]), Math.abs(v - frames[k].pixels[i]));
                if (error > peak) [peak, at] = [error, i];
            });
            assert(peak < (quality === 95 ? 14 : 26), `${kind} trial ${trial}, frame ${k}, byte ${at} is off by ${peak.toFixed(1)}`);
        });
    }
}
assert(mixed >= 8, `only ${mixed} files have both kinds of frames`);
// Where a whole group is transparent, its neighbors lend it their colors.
// On the third screen the same stripes must give it the same color again,
// even if only some of the neighbors would be painted over the second.
// Small differences between neighbors, the same on all screens, make frames with losses
// smaller than those without. Only these borrow colors.
async function clearStripes(w, h, color) {
    const frames = many(3, k => {
        const pixels = Buffer.alloc(4 * w * h);
        for (let y = 0; y < h; y++)
            for (let x = 0; x < w; x++) {
                const rgb = color(x, y, k);
                if (rgb) pixels.set([...rgb.map(v => v ^ Math.imul(y * w + x + 7, 2654435761) >>> 29), 255], 4 * (y * w + x));
            }
        return { w, h, x: 0, y: 0, pixels, delay: 1, unit: 10, gone: 0, blend: 0 };
    });
    for (const make of [gifFile, pngFile]) {
        const file = make({ w, h, frames, plays: 1, shared: true });
        const [exact] = await oursMoving([file]);
        assert.deepEqual(exact.screens[0], exact.screens[2]);
        for (const [quality, most] of [[80, 26], [50, 40]]) {
            const { data } = await convert(file, { quality });
            const [first, , last] = webpFrames(Buffer.from(data), w, h).map(f => f.lossy);
            assert(first && (last || quality === 80), `the frames at quality ${quality} should have losses`);
            const [{ screens: [before, , after] }] = await bySharp([data]);
            for (let i = 0; i < before.length; i++) {
                if (i % 4 === 3) assert.equal(after[i], before[i]);
                else if (before[i | 3]) assert(Math.abs(before[i] - after[i]) < most, `stripes changed at byte ${i} by ${Math.abs(before[i] - after[i])}, quality ${quality}`);
            }
        }
    }
}
await clearStripes(79, 57, (x, y, k) => {
    if (x % 13 === 1 || y % 11 < 2) return;
    const patch = x >= 67 && y >= 48 && y < 55 || x <= 2 && y <= 3;
    return k === 1 && patch ? [240, 30, 8] : y & 4 ? [235, 180, 50] : [25, 90, 204];
});
// The rows on either side of the cut at y = 20 are identical. The
// transparent group in each gets a different color from outside them.
await clearStripes(64, 64, (x, y, k) => {
    if (y >= 18 && y < 22 && x >= 31 && x < 34 || y === 22 && x === 29) return;
    if (k === 1 && y >= 24 && y < 32 && x >= 24 && x < 40) return [238, 16, 34];
    return y < 22 ? [255, 255, 0] : [0, 0, 255];
});
console.log("Moving squares leave no old colors");
