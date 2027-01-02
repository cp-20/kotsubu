// The screens of random animations stay right. An encoder leaves out what it takes for unchanged, so a mistake
// would show old pixels.
import assert from "node:assert/strict";
import { test } from "node:test";
import { convert as convertGiven } from "kotsubu";
import { apngOf, riff } from "./inputs.mjs";
import { gifOf, gifScreens, pngScreens, random, randomGif } from "./screens.mjs";
import { wide } from "../native/test/wide.mjs";
const convert = wide(convertGiven);

// The screens of a file, or those at the times of these frames of a GIF file
const screens = async (file, options, frames) => pngScreens((await convert(file, { format: "png", ...options })).data, frames?.map(f => 10 * f.delay));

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
        const lossless = await screens((await convert(file, { quality: 100 })).data, {}, frames);
        assert(lossless.every((x, k) => x.equals(exact[k])), `${name}: a lossless screen is wrong`);
        // At a high quality, but not without losses
        compare(await screens((await convert(file, { quality: 89 })).data, {}, frames), exact, w, name);
        // GIF files take another way at this quality, and many of these frames are stored without losses.
        compare(await screens((await convert(file, { quality: 95 })).data, {}, frames), exact, w, `${name}, quality 95`);
        // The same screens in other files, of which only the rectangles say what changes
        const copy = Buffer.from((await convert(file, { quality: seed % 2 ? 100 : 89, format: seed % 2 ? "webp" : "png" })).data);
        compare(await screens((await convert(copy, { quality: 89 })).data, {}, frames), exact, w, `${name}, from another format`);
        compare(await screens((await convert(file, { format: "avif", quality: 89 })).data, {}, frames), exact, w, `${name}, AVIF`);
        const width = 1 + some(w), reduced = await screens(file, { width }, frames);
        // The frames of all sources become smaller in the same way for AVIF as for PNG.
        const other = await screens(copy, { width }, frames), shown = await screens((await convert(copy, { format: "avif", quality: 100, width })).data, {}, frames);
        assert(shown.length === other.length && shown.every((x, k) => x.equals(other[k])), `${name}: a lossless screen of an AVIF file from another format is wrong, ${width} pixels wide`);
        // Pixels of other files can be partly transparent, so they are reduced in another way.
        compare(await screens((await convert(copy, { quality: 89, width })).data, {}, frames), await screens(copy, { width }, frames), width, `${name}, from another format, ${width} pixels wide`);
        compare(await screens((await convert(file, { quality: 89, width })).data, {}, frames), reduced, width, `${name}, ${width} pixels wide`);
        const moving = await screens((await convert(file, { format: "avif", quality: 100, width })).data, {}, frames);
        assert(moving.length === reduced.length && moving.every((x, k) => x.equals(reduced[k])), `${name}: a lossless screen of an AVIF file is wrong, ${width} pixels wide`);
    }
});
for (let i = 0; i < 6; i++) part(1 + 50 * i, 51 + 50 * i);

// Without a search, the first one takes 302,238 bytes and the second one 21,726. The same picture alone takes 776 and 272.
test("a large first frame that repeats is searched like a still picture", async () => {
    const w = 1024, h = 512, colors = Array.from({ length: 32 }, (_, i) => [i * 83 & 255, i * 151 & 255, i * 199 & 255]);
    for (const [name, index] of [["tiles", (x, y) => (x + 11 * y) % 23], ["bars", (x, y) => y % 8 ? 0 : x % 5]]) {
        const frames = [{ x: 0, y: 0, w, h, indices: Uint8Array.from({ length: w * h }, (_, i) => index(i % w, Math.floor(i / w))), gone: 1, delay: 10 },
            { x: 6, y: 4, w: 1, h: 1, indices: Uint8Array.of(31), gone: 1, delay: 10 }];
        const file = gifOf(w, h, colors, frames), { data } = await convert(file, { quality: 100 }), exact = gifScreens(w, h, colors, frames);
        assert((await screens(data)).every((x, k) => x.equals(exact[k])), `${name}: a screen is wrong`);
        assert(data.length < 1200, `${name}: ${data.length} bytes`);
    }
});

// Two small changes in opposite corners, once as a GIF file and once as the same frames in others
// No change is larger than one between black and white, or between two strong colors. If the result kept old pixels anywhere, the
// error would be hundreds of times as large.
test("fine patterns can turn into their opposite", async () => {
    const w = 96, h = 72, pairs = [[[0, 0, 0], [255, 255, 255]], [[0, 0, 255], [255, 255, 0]]], delay = 10, gone = 1;
    const patterns = { points: (x, y) => x + y & 1, columns: x => x & 1, rows: (x, y) => y & 1, "2 pixels": (x, y) => (x >> 1) + (y >> 1) & 1, "8 pixels": (x, y) => (x >> 3) + (y >> 3) & 1, "one color": () => 0 };
    for (const [name, pattern] of Object.entries(patterns)) for (const colors of pairs) {
        // The third frame keeps some columns.
        const frames = [0, 1, 0, 1].map((turn, k) => ({ x: 0, y: 0, w, h, gone, delay, indices: Uint8Array.from({ length: w * h }, (_, i) => pattern(i % w, i / w | 0) ^ (k === 2 && i % w < 40 ? 1 : turn)) }));
        const file = gifOf(w, h, colors, frames), wanted = gifScreens(w, h, colors, frames);
        for (const [quality, most] of [[30, 20], [60, 8], [90, 3]]) for (const options of [{ format: "avif", colors: "simple" }, { format: "avif", colors: "fine" }, { format: "webp" }]) {
            const shown = await screens((await convert(file, { quality, ...options })).data);
            assert.equal(shown.length, wanted.length);
            shown.forEach((screen, k) => {
                let sum = 0;
                for (let at = 0; at < screen.length; at += 4) sum += Math.abs(light(screen, at) - light(wanted[k], at));
                const off = 4 * sum / screen.length;
                assert(off < most, `${name}, ${colors.join(" and ")}, ${JSON.stringify(options)}, quality ${quality}: screen ${k} is off by ${off.toFixed(1)}`);
            });
        }
    }
});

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

// Where each frame of a WebP file is, and how it's stored: "VP8 " with losses, also behind a chunk for transparent pixels, or "VP8L"
function storedFrames(data) {
    const out = Buffer.from(data), frames = [];
    for (let i = 12; i < out.length; i += 8 + out.readUInt32LE(i + 4) + 1 & ~1)
        if (out.toString("latin1", i, i + 4) === "ANMF") frames.push([2 * out.readUIntLE(i + 8, 3), 2 * out.readUIntLE(i + 11, 3), out.readUIntLE(i + 14, 3) + 1, out.readUIntLE(i + 17, 3) + 1, out.toString("latin1", i + 24, i + 28).replace("ALPH", "VP8 ")]);
    return frames;
}

// The encoder leaves out whole squares of 4 × 4 pixels, and the last ones of a row or column can be smaller. So at each size of them, the
// first and the last pixels change, and nothing between them.
test("the last column and the last row change like all others", async () => {
    const some = random(9), colors = [[0, 0, 0], [255, 255, 255], ...Array.from({ length: 254 }, () => [80 + some(90), 80 + some(90), 80 + some(90)])];
    for (let more = 1; more <= 8; more++) {
        const w = 64 + more, h = 56 + more, edge = (x, y) => x === w - 1 || y === h - 1, noise = Uint8Array.from({ length: w * h }, () => 2 + some(254));
        // A part in the corner has other noise each time, so that a frame with losses is the smaller one.
        const frame = turned => ({ x: 0, y: 0, w, h, gone: 1, delay: 10, indices: noise.map((n, i) => edge(i % w, Math.floor(i / w)) || !i ? turned : i % w < 32 && i < 32 * w ? 2 + some(254) : n) });
        const gif = gifOf(w, h, colors, [frame(0), frame(1), frame(0)]);
        for (const [name, file] of [["GIF", gif], ["PNG", Buffer.from((await convert(gif, { format: "png" })).data)], ["WebP", Buffer.from((await convert(gif, { quality: 100 })).data)]])
            for (const quality of [60, 80, 89]) {
                const { data } = await convert(file, { format: "webp", quality }), about = `${name}, ${w} × ${h}, quality ${quality}`;
                assert(storedFrames(data).every(([, , , , kind]) => kind !== "VP8L"), `${about}: ${JSON.stringify(storedFrames(data))}`);
                (await screens(data)).forEach((screen, k) => {
                    for (let i = 0; i < w * h; i++)
                        if (edge(i % w, Math.floor(i / w)))
                            assert(k === 1 ? light(screen, 4 * i) > 170 : light(screen, 4 * i) < 85, `${about}: ${i % w}, ${Math.floor(i / w)} of screen ${k} is ${light(screen, 4 * i).toFixed()}`);
                });
            }
    }
});

// Such a frame only says "the one before again". The first one can't be shown again, so the second one is a usual one.
// Frames of up to 10 ms stay on their own, because browsers show them for longer. The second frame does, too.
test("a frame of an AVIF animation in which nothing changed needs a few bytes or none, and keeps its time", async () => {
    const some = random(11), w = 120, h = 80, colors = Array.from({ length: 64 }, () => [some(256), some(256), some(256)]);
    const pictures = Array.from({ length: 3 }, () => Uint8Array.from({ length: w * h }, () => some(64))), order = [0, 0, 0, 0, 1, 1, 1, 2, 0, 0], delays = [3, 5, 2, 30, 4, 1, 2, 7, 6, 8], merged = [3, 37, 4, 1, 2, 7, 14];
    const gif = numbers => gifOf(w, h, colors, numbers.map(([n, delay]) => ({ x: 0, y: 0, w, h, indices: pictures[n], gone: 1, delay })));
    const all = gif(order.map((n, i) => [n, delays[i]])), few = gif([[0, 3], [0, 5], [1, 4], [2, 7], [0, 6]]);
    for (const quality of [50, 100]) {
        const [long, short, exact] = [await convert(all, { format: "avif", quality }), await convert(few, { format: "avif", quality }), await convert(all, { quality: 100 })];
        assert.equal(long.frames, merged.length);
        assert(long.data.length - short.data.length <= 2 * 20, `${long.data.length} bytes, and ${short.data.length} without them`);
        // As WebP, the times are easy to find.
        const again = Buffer.from((await convert(Buffer.from(long.data), { quality: 100 })).data), times = [];
        for (let i = 12; i < again.length; i += 8 + again.readUInt32LE(i + 4) + 1 & ~1)
            if (again.toString("latin1", i, i + 4) === "ANMF") times.push(again.readUIntLE(i + 20, 3) / 10);
        assert.deepEqual(times, merged);
        const moments = delays.map(delay => ({ delay })), shown = await screens(Buffer.from(long.data), {}, moments), wanted = await screens(Buffer.from(exact.data), {}, moments);
        for (const [i, n] of order.entries()) {
            if (quality === 100) assert.deepEqual(shown[i], wanted[i]);
            else if (i && n === order[i - 1] && i > 1) assert.deepEqual(shown[i], shown[i - 1]);
        }
    }
});

// A frame can have squares of the last ones, but only a few of them are kept.
test("what comes back in an AVIF animation needs few bytes", async () => {
    const some = random(12), w = 200, h = 136, colors = Array.from({ length: 64 }, () => [some(256), some(256), some(256)]), noise = () => Uint8Array.from({ length: w * h }, () => some(64));
    const page = noise(), menu = noise(), gif = frames => gifOf(w, h, colors, frames.map(indices => ({ x: 0, y: 0, w, h, indices, gone: 1, delay: 5 })));
    // A menu opens and closes, and something else changes at the same time.
    const frame = (open, k) => page.map((n, i) => open && i % w > 40 && i % w < 170 && i / w > 20 && i / w < 110 ? menu[i] : i % w < 16 && i < 16 * w ? (n + k) % 64 : n);
    const frames = [0, 1, 0, 0, 1, 1, 0, 1, 0].map(frame);
    for (const quality of [60, 100]) {
        const all = await convert(gif(frames), { format: "avif", quality }), few = await convert(gif(frames.slice(0, 2)), { format: "avif", quality });
        assert(all.data.length < 1.25 * few.data.length, `${all.data.length} bytes for all frames, and ${few.data.length} for two`);
        const shown = await screens(Buffer.from(all.data)), wanted = await screens(gif(frames));
        if (quality === 100) shown.forEach((screen, k) => assert.deepEqual(screen, wanted[k]));
        else compare(shown, wanted, w, "a menu");
    }
});

// Everything moves at the same time, each part in its own way: one shift for the whole frame doesn't help.
test("AVIF animations know where each part comes from, but not with effort \"fast\"", async () => {
    const some = random(13), w = 256, h = 192, colors = Array.from({ length: 64 }, () => [some(256), some(256), some(256)]), side = 48;
    const parts = Array.from({ length: 12 }, (_, i) => ({ x: 8 + i % 4 * 64, y: 8 + (i >> 2) * 64, across: some(5) - 2, down: some(5) - 2, pixels: Uint8Array.from({ length: side * side }, () => some(64)) }));
    const frame = k => {
        const all = new Uint8Array(w * h);
        for (const { x, y, across, down, pixels } of parts)
            for (let i = 0; i < side * side; i++) {
                const left = x + across * k + i % side, top = y + down * k + Math.floor(i / side);
                if (left >= 0 && left < w && top >= 0 && top < h) all[top * w + left] = pixels[i];
            }
        return { x: 0, y: 0, w, h, indices: all, gone: 1, delay: 5 };
    };
    const gif = gifOf(w, h, colors, Array.from({ length: 6 }, (_, k) => frame(k))), wanted = await screens(gif);
    const efforts = ["fast", "balanced", "small"], [without, ...others] = await Promise.all(efforts.map(effort => convert(gif, { format: "avif", quality: 70, effort })));
    for (const { data } of others) {
        assert(data.length < without.data.length / 2, `${data.length} bytes, and ${without.data.length} without vectors`);
        compare(await screens(Buffer.from(data)), wanted, w, "parts that move");
    }
    // With one color for 2 × 2 pixels, parts that move by an odd number of pixels also need a correction.
    const errors = await Promise.all(efforts.map(async effort => {
        const shown = await screens(Buffer.from((await convert(gif, { format: "avif", quality: 90, effort, colors: "simple" })).data));
        let sum = 0;
        for (const [k, want] of wanted.entries())
            for (let y = 0; y < h; y += 2)
                for (let x = 0; x < w; x += 2) {
                    let blue = 0;
                    for (const at of [0, 1, w, w + 1].map(i => 4 * (y * w + x + i))) blue += shown[k][at + 2] - light(shown[k], at) - want[at + 2] + light(want, at);
                    sum += blue * blue / 16;
                }
        return sum / (wanted.length * w * h / 4);
    }));
    for (const error of errors.slice(1)) assert(error < 1.3 * errors[0], `an error of ${error} in the colors, and ${errors[0]} without vectors`);
    const exact = await convert(gif, { format: "avif", quality: 100, effort: "small" });
    (await screens(Buffer.from(exact.data))).forEach((screen, k) => assert.deepEqual(screen, wanted[k]));
});

// With 256 colors or more, a frame without losses keeps the pixels that stay, too, if it gets smaller like that. The encoder learns in
// the middle of it whether a new pixel isn't opaque. Then the frame needs all pixels, and the next one has to know what is on the screen.
test("pixels stay in frames with many colors", async () => {
    const some = random(11), color = alpha => (alpha << 24 | some(1 << 24)) >>> 0;
    for (let w = 1; w <= 41; w++) {
        const h = 1 + some(40), n = w * h, canvas = Uint32Array.from({ length: n }, () => color(255)), shown = [], soft = w % 3;
        for (let k = 0; k < 7; k++) {
            if (k) for (let i = 0; i < n; i++) if (some(10) < k % 4) canvas[i] = color(255);
            // Colors that are almost the same, and at the end of a row a pixel that isn't opaque
            const near = some(n);
            if (canvas[near]) canvas[near] ^= 1;
            if (soft && k % 3 === 2) canvas[n - 1 - w * some(h)] = soft === 1 ? 0 : color(128);
            shown.push(Buffer.from(canvas.slice().buffer));
        }
        const rows = pixels => Buffer.concat(Array.from({ length: h }, (_, y) => Buffer.concat([Buffer.alloc(1), pixels.subarray(4 * w * y, 4 * w * (y + 1))])));
        const file = apngOf(w, h, { frames: shown.map(pixels => ({ x: 0, y: 0, w, h, rows: rows(pixels), delay: 1, unit: 10, gone: 0, blend: 0 })) });
        const { data } = await convert(file, { format: "webp", quality: 100 });
        (await screens(data)).forEach((screen, k) => assert(shown[k].equals(screen), `${w} × ${h}: screen ${k} is wrong`));
        if (!soft && n >= 600) {
            const out = Buffer.from(data), first = out.indexOf("ANMF"), next = out.indexOf("ANMF", first + 4), sizes = [first, next].map(at => out.readUInt32LE(at + 4));
            assert(sizes[1] < sizes[0] / 2, `${w} × ${h}: a frame with a tenth of the pixels takes ${sizes[1]} bytes, and all of them ${sizes[0]}`);
        }
    }
});

// A frame of this kind for a rectangle, and a few more pixels around it for the colors that a change reaches
function assertStored([x, y, w, h, kind], [left, top, columns, rows], wanted) {
    const text = `${kind} at ${x},${y} ${w}x${h} for ${left},${top} ${columns}x${rows}`;
    assert.equal(kind, wanted, text);
    assert(x <= left && y <= top && x + w >= left + columns && y + h >= top + rows, text);
    assert(x >= left - 4 && y >= top - 4 && x + w <= left + columns + 4 && y + h <= top + rows + 4, text);
}

// The encoder writes a picture with more than 2^19 pixels at once.
for (const [w, h] of [[160, 120], [1000, 600]]) test(`a small change of a lossy picture with transparent pixels never becomes a whole one, ${w} × ${h}`, async () => {
    const some = random(5);
    // Colors that change from pixel to pixel. Some pixels are transparent, also in what changes.
    const rows = (a, b) => Buffer.concat(Array.from({ length: b }, () => Buffer.from([0, ...Array.from({ length: a }, () => some(5) ? [some(256), some(256), some(256), 255] : [0, 0, 0, 0]).flat()])));
    const frame = (x, y, a, b) => ({ x, y, w: a, h: b, rows: rows(a, b), delay: 1, unit: 10, gone: 0, blend: 0 });
    const file = apngOf(w, h, { frames: [frame(0, 0, w, h), frame(31, 21, 40, 31), frame(3, 5, 1, 1), frame(20, 10, 120, 100)] });
    const { data } = await convert(file, { format: "webp", quality: 80 }), frames = storedFrames(data);
    // The small ones are exact. Then the colors at their edges can't mix with those around them.
    assertStored(frames[1], [31, 21, 40, 31], "VP8L");
    assertStored(frames[2], [3, 5, 1, 1], "VP8L");
    if (w === 160) assert.deepEqual(frames[3].slice(0, 4), [0, 0, w, h]);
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
    // Both show the same pixels.
    assertStored(frames[1], [x, y, a, b], "VP8 ");
    assertStored(frames[3], [x, y, a, b], "VP8L");
    const [shown, wanted] = await Promise.all([screens(data), screens(file)]);
    for (let line = y; line < y + b; line++) {
        const at = 4 * (line * w + x);
        assert.deepEqual(shown[3].subarray(at, at + 4 * a), wanted[3].subarray(at, at + 4 * a));
    }
});

test("each frame of a lossy animation is stored in the smaller way", async () => {
    const some = random(8), w = 240, h = 160, grays = Array.from({ length: 120 }, (_, i) => [2 * i, 2 * i, 2 * i]);
    // A smooth area with noise is much smaller with losses, and a few pixels are smaller without them.
    const first = Uint8Array.from({ length: w * h }, (_, i) => (i % w) / 2.5 + some(24)), frames = [{ x: 0, y: 0, w, h, indices: first, gone: 1, delay: 10 }];
    for (let k = 0; k < 4; k++) {
        const indices = Uint8Array.from(frames.at(-1).indices);
        for (let i = 0; i < 6; i++) indices[some(w * h)] = 119;
        frames.push({ x: 0, y: 0, w, h, indices, gone: 1, delay: 10 });
    }
    const file = gifOf(w, h, grays, frames), sources = [file, Buffer.from((await convert(file, { quality: 100 })).data)];
    for (const source of sources) {
        const small = Buffer.from((await convert(source, { quality: 90 })).data);
        assert.deepEqual(storedFrames(small).map(f => f[4]), ["VP8 ", "VP8L", "VP8L", "VP8L", "VP8L"]);
        assert(small.length < 0.7 * sources[1].length, `${small.length} bytes, ${sources[1].length} without losses`);
    }
});

// A lossy frame has squares of 4 × 4 pixels, and those of the result should be the same ones.
test("a frame begins between the squares of a lossy source", async () => {
    const some = random(10), w = 160, h = 120, side = 60, gray = [128, 128, 128, 255];
    const rows = (a, b, color) => Buffer.concat(Array.from({ length: b }, (_, y) => Buffer.from([0, ...Array.from({ length: a }, (_, x) => color(x, y)).flat()])));
    // One picture, and what a frame of an animation has of its file
    const picture = async (a, b, color, quality) => {
        const file = apngOf(a, b, { frames: [{ x: 0, y: 0, w: a, h: b, rows: rows(a, b, color), delay: 1, unit: 10, gone: 0, blend: 0 }] });
        const { data } = await convert(file, { format: "webp", quality }), start = Buffer.from(data).toString("latin1", 12, 16) === "VP8X" ? 30 : 12;
        return Buffer.from(data).subarray(start);
    };
    const u24 = n => Buffer.from([n, n >> 8, n >> 16]);
    const frame = (x, y, a, b, data) => riff("ANMF", Buffer.concat([u24(x / 2), u24(y / 2), u24(a - 1), u24(b - 1), u24(50), Buffer.alloc(1), data]));
    const noise = Array.from({ length: side * side }, () => [some(256), some(256), some(256), 255]);
    // The same 40 × 40 pixels at 43, 31 of the canvas change, but the frames with them begin at different places.
    const stored = async (left, top, exact, options) => {
        const inside = (x, y) => x + left >= 43 && x + left < 83 && y + top >= 31 && y + top < 71;
        const change = await picture(side, side, (x, y) => inside(x, y) ? noise[(y + top - 31) * side + x + left - 43] : [0, 0, 0, 0], exact ? 100 : 80);
        const frames = [frame(0, 0, w, h, await picture(w, h, () => gray, 100)), frame(left, top, side, side, change)];
        const file = riff("RIFF", Buffer.concat([Buffer.from("WEBP"), riff("VP8X", Buffer.concat([Buffer.from([18, 0, 0, 0]), u24(w - 1), u24(h - 1)])), riff("ANIM", Buffer.alloc(6)), ...frames]));
        const [, found] = storedFrames((await convert(file, { format: "webp", quality: 80, ...options })).data);
        assert.equal(found[4], "VP8 ", `${left},${top}`);
        return found;
    };
    const places = [[24, 12], [26, 12], [24, 14], [26, 14]];
    for (const [left, top] of places) {
        const [x, y, a, b] = await stored(left, top, false), text = `${a}x${b} at ${x},${y} for a frame at ${left},${top}`;
        assert.deepEqual([(x - left) % 4, (y - top) % 4], [0, 0], text);
        // It has all of the change, the rest of its squares, and at most one more square on each side, which stays as it is.
        assert(x <= 43 && y <= 31 && x + a >= 83 && y + b >= 71, text);
        assert(x >= 43 - 7 && y >= 31 - 7 && x + a <= 83 + 7 && y + b <= 71 + 7, text);
    }
    // Without losses, or after a reduction, there are no squares. So it doesn't matter where the frame of the source begins.
    for (const [exact, options] of [[true, {}], [false, { width: 120 }]]) {
        const all = await Promise.all(places.map(([left, top]) => stored(left, top, exact, options)));
        for (const found of all) assert.deepEqual(found, all[0]);
    }
});

// Rows of cells with these colors, for an animated PNG file
function cellRows(some, w, h, cell, colors) {
    const rows = Buffer.alloc((1 + 4 * w) * h);
    for (let y = 0, line = 0; y < h; y++, line += 1 + 4 * w)
        if (y % cell) rows.copy(rows, line, line - 1 - 4 * w, line);
        else for (let x = 0, color; x < w; x++) {
            if (x % cell === 0) color = colors[some(colors.length)];
            rows.set(color, line + 1 + 4 * x);
        }
    return rows;
}
const colorsOf = (some, n, clear) => Array.from({ length: n }, (_, i) => clear && !i ? [0, 0, 0, 0] : [some(256), some(256), some(256), 255]);

// Lossy frames of such drawings can need many times the bytes, up to more than a file may have.
for (const [side, colors, cell, clear, name] of [[1000, 16, 8, false, "on a large canvas"], [720, 4, 2, true, "where all frames are noise"], [724, 4, 1, false, "just below 2^19 pixels"]])
    test(`a drawing with few colors has no losses at a high quality, ${name}`, async () => {
        const some = random(9), all = colorsOf(some, colors, clear), quarter = side / 2;
        const frame = (x, y, w, h) => ({ x, y, w, h, rows: cellRows(some, w, h, cell, all), delay: 1, unit: 10, gone: 0, blend: 0 });
        const file = apngOf(side, side, { frames: [frame(0, 0, side, side), frame(0, 0, side, side), frame(100, 60, quarter, quarter)] });
        const exact = (await convert(file, { format: "webp", quality: 100 })).data;
        for (const quality of [90, 95]) assert(Buffer.from((await convert(file, { format: "webp", quality })).data).equals(exact), `quality ${quality}`);
    });

// Between two lines of text, many pixels stay the same. A frame with holes there would break the patterns of the letters.
test("a new text on an opaque screen needs no more bytes than on a transparent one", async () => {
    const w = 320, h = 160, some = random(7), letters = Array.from({ length: 60 }, () => Array.from({ length: 128 }, (_, i) => i % 8 > 0 && i > 7 && some(4) === 0)), text = Array.from({ length: 800 }, () => some(60));
    const screen = (k, back) => {
        const rows = Buffer.alloc((1 + 4 * w) * h);
        for (let y = 0; y < h; y++)
            for (let x = 0; x < w; x++) {
                const letter = letters[text[((y >> 4) + k) * 40 + (x >> 3)]];
                rows.set(letter[(y % 16) * 8 + x % 8] ? [224, 224, 224, 255] : back, y * (1 + 4 * w) + 1 + 4 * x);
            }
        return { x: 0, y: 0, w, h, rows, delay: 1, unit: 10, gone: 0, blend: 0 };
    };
    const [opaque, clear] = await Promise.all([[16, 16, 32, 255], [0, 0, 0, 0]].map(async back => (await convert(apngOf(w, h, { frames: Array.from({ length: 8 }, (_, k) => screen(k, back)) }), { format: "webp", quality: 80 })).data.length));
    assert(opaque <= 1.05 * clear, `${opaque} and ${clear} bytes`);
});

// Such a pattern has many coefficients, but each takes less than half a bit. An estimate that doesn't know this takes the way without losses, with 4 times the bytes.
test("an animation of a regular pattern isn't much larger than a still picture of it", async () => {
    const w = 256, h = 220, some = random(3), pattern = Array.from({ length: w * h }, (_, i) => 100 + 24 * (i % w + Math.floor(i / w) & 1) + 2 * some(4));
    const frame = k => {
        const rows = Buffer.alloc((1 + 4 * w) * h);
        for (let y = 0; y < h; y++)
            for (let x = 0; x < w; x++) {
                const v = k && x >= 20 * k && x < 20 * k + 12 && y > 50 && y < 60 ? 220 : pattern[y * w + x];
                rows.set([v, v, v, 255], y * (1 + 4 * w) + 1 + 4 * x);
            }
        return { x: 0, y: 0, w, h, rows, delay: 1, unit: 10, gone: 0, blend: 0 };
    };
    const [still, moving] = await Promise.all([1, 6].map(async count => (await convert(apngOf(w, h, { frames: Array.from({ length: count }, (_, k) => frame(k)) }), { format: "webp", quality: 80 })).data.length));
    assert(moving <= 1.5 * still, `${moving} and ${still} bytes`);
});

// The kind of each frame, and its bytes
function frameSizes(data) {
    const out = Buffer.from(data), frames = [];
    for (let i = 12; i < out.length; i += 8 + out.readUInt32LE(i + 4) + 1 & ~1)
        if (out.toString("latin1", i, i + 4) === "ANMF") frames.push([out.toString("latin1", i + 24, i + 28), out.readUInt32LE(i + 4) - 16]);
    return frames;
}

test("a frame of an animation that gets smaller only has losses if it is clearly shorter then", async () => {
    // Squares in strong colors are short without losses, and a smooth slope is with them. Each frame has more of the slope.
    const some = random(5), w = 128, h = 128, colors = Array.from({ length: 128 }, (_, i) => i < 120 ? [60 + i, 70 + i, 50 + i] : [i & 1 ? 255 : 0, i & 2 ? 255 : 0, i & 4 ? 255 : 0]), frames = [];
    for (let k = 0; k < 60; k++) {
        const small = Uint8Array.from({ length: w * h }, (_, i) => i < 2 * k * w ? (i % w + Math.floor(i / w) + 3 * k) % 240 >> 1 : 60);
        for (let n = 0; n < 150; n++) {
            const side = 2 + some(7), left = some(w - side), top = some(h - side), color = 120 + some(8);
            for (let y = top; y < top + side; y++) small.fill(color, y * w + left, y * w + left + side);
        }
        const indices = Uint8Array.from({ length: 4 * w * h }, (_, i) => small[(Math.floor(i / (2 * w)) >> 1) * w + (i % (2 * w) >> 1)]);
        frames.push({ x: 0, y: 0, w: 2 * w, h: 2 * h, indices, gone: 1, delay: 10 });
    }
    const file = Buffer.from((await convert(gifOf(2 * w, 2 * h, colors, frames), { lossless: true })).data), sizes = frameSizes((await convert(file, { width: w, quality: 80 })).data);
    // With losses, they all take about as many bytes. Without them, some take more than that, but only up to an eighth.
    const [lossy, exact] = [f => f !== "VP8L", f => f === "VP8L"].map(kind => sizes.filter(f => kind(f[0])).map(f => f[1]));
    assert(lossy.length > 20 && Math.max(...lossy) < 1.2 * Math.min(...lossy), `with losses: ${lossy}`);
    const mean = lossy.reduce((a, b) => a + b) / lossy.length, longest = Math.max(...exact);
    assert(longest > 1.05 * mean && longest < 1.125 * Math.max(...lossy), `${longest} bytes without losses, ${mean.toFixed()} with them`);
});
