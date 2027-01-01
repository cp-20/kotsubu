// The option frame: one picture of an animation has to look like that screen of it, and the rest of the file doesn't matter.
import assert from "node:assert/strict";
import { test } from "node:test";
import sharp from "sharp";
import { convert, metadata, optimize } from "kotsubu";
import { partSide } from "../dist/engine/geometry.mjs";
import { light } from "../dist/engine/light.mjs";
import { animated, apngOf, chunk, flat as flatFiles, flatMovie, heic, movie, png, riff, svg } from "./inputs.mjs";
import { gifOf, gifScreens, pngScreens, random, randomGif } from "./screens.mjs";

const pixels = async file => { const { data, info } = await sharp(file).ensureAlpha().raw().toBuffer({ resolveWithObject: true }); return Object.assign(data, { w: info.width, h: info.height }); };
// Nobody sees the colors of transparent pixels.
const seen = data => { const shown = Buffer.from(data); for (let i = 0; i < shown.length; i += 4) if (!shown[i + 3]) shown.fill(0, i, i + 4); return shown; };
const still = async (file, frame, options) => seen(await pixels((await convert(file, { format: "png", frame, ...options })).data));

for (const part of [0, 1, 2, 3]) test(`each frame of random animations, part ${part}`, async () => {
    for (let seed = part; seed < 60; seed += 4) {
        const some = random(seed), { w, h, colors, frames } = randomGif(some), file = gifOf(w, h, colors, frames), screens = gifScreens(w, h, colors, frames), name = `seed ${seed}`;
        for (let k = 0; k < screens.length; k++) assert((await still(file, k)).equals(seen(screens[k])), `${name}: frame ${k} of a GIF file`);
        assert((await still(file, screens.length + some(1000))).equals(seen(screens.at(-1))), `${name}: the last frame`);
        for (const format of ["webp", "png", "avif"]) {
            // It can have fewer frames than its source.
            const other = await convert(file, { format, quality: 100 }), all = pngScreens((await convert(other.data, { format: "png" })).data);
            for (let k = 0; k < other.frames; k += 1 + some(2)) assert((await still(other.data, k)).equals(seen(all[k])), `${name}: frame ${k} of ${other.frames} in a file as ${format}`);
        }
        // A frame gets smaller in another way than a still picture. But both have to look like the whole frame.
        const width = 1 + some(w), k = some(screens.length), one = await convert(file, { format: "png", frame: k, width }), like = await sharp(screens[k], { raw: { width: w, height: h, channels: 4 } }).png().toBuffer();
        const shown = await pixels(one.data), wanted = await pixels((await convert(like, { format: "png", width })).data);
        assert.deepEqual([one.frames, one.width, one.height], [1, wanted.w, wanted.h], name);
        const light = (p, i) => p[i + 3] / 255 * (0.299 * p[i] + 0.587 * p[i + 1] + 0.114 * p[i + 2]);
        let sum = 0;
        for (let i = 0; i < shown.length; i += 4) sum += light(shown, i) - light(wanted, i);
        assert(Math.abs(sum) * 4 / shown.length < 12, `${name}: frame ${k} with a width of ${width} is off by ${sum * 4 / shown.length}`);
    }
});

test("a frame is a still picture in any format", async () => {
    for (const format of ["webp", "png", "jpeg", "baseline-jpeg", "avif", "auto"]) for (const frame of [0, 1]) {
        const result = await convert(movie(), { format, frame, width: 20 });
        assert.deepEqual([result.frames, (await metadata(result.data)).frames], [1, 1], format);
    }
    const source = await metadata(movie()), avif = (await convert(movie(), { format: "avif" })).data;
    for (const file of [movie(), avif]) for (const accept of [["avif"], ["jpeg"], ["avif", "webp", "jpeg", "png"]]) for (const frame of [0, 1]) {
        const result = await convert(file, { accept, frame });
        assert.deepEqual([result.frames, result.width, result.height], [1, source.width, source.height]);
        assert(accept.includes(result.format));
    }
});

test("optimize() doesn't return an animation instead of its frame", async () => {
    const files = [movie(), ...await Promise.all(["webp", "png", "avif"].map(async format => (await convert(movie(), { format })).data))];
    for (const file of files) for (const frame of [0, 1, 99]) {
        const result = await optimize(file, { frame, format: "png" });
        assert.deepEqual([result.action, result.frames], ["encoded", 1]);
    }
});

test("still pictures don't change", async () => {
    const flat = [[9, 9, 9], [200, 30, 30], [20, 30, 200]], single = gifOf(8, 6, flat, [{ x: 0, y: 0, w: 8, h: 6, indices: Array(48).fill(1), delay: 1, gone: 1 }]);
    for (const file of [png(), svg, heic, single, (await convert(png(), { format: "jpeg" })).data, (await convert(png())).data, (await convert(png(), { format: "avif" })).data])
        for (const call of [convert, optimize]) assert.deepEqual(await call(file, { frame: 3 }), await call(file, {}));
});

const plain = (w, h, color) => Buffer.concat(Array.from({ length: h }, () => Buffer.concat([Buffer.alloc(1), Buffer.alloc(4 * w, Buffer.from(color))])));
const whole = { w: 9, h: 7, x: 0, y: 0, delay: 1, unit: 10, gone: 0, blend: 0 }, red = [255, 0, 0, 255], blue = [0, 0, 255, 255], green = [0, 255, 0, 255];
const first = async (file, frame = 0) => [...(await still(file, frame)).subarray(0, 4)];

test("the picture of a PNG file that isn't a frame", async () => {
    const frames = [{ ...whole, rows: plain(9, 7, red) }, { ...whole, rows: plain(9, 7, blue) }];
    for (const poster of [undefined, plain(9, 7, green)]) for (const size of [Infinity, 5]) {
        const file = apngOf(9, 7, { frames, poster, size });
        assert.deepEqual([await first(file), await first(file, 1), await first(file, 2)], [red, blue, blue]);
    }
});

// The part of a screen with this shape
function part(screen, w, h, { width, height, position: { x = 0.5, y = 0.5 } = {} }) {
    const pw = partSide(w, h, width, height), ph = partSide(h, w, height, width);
    // As in native/geometry.h, in 65536ths
    const [left, top] = [[w - pw, x], [h - ph, y]].map(([room, at]) => Math.floor((room * Math.round(65536 * at) + 32768) / 65536));
    return Buffer.concat(Array.from({ length: ph }, (_, row) => screen.subarray(4 * ((top + row) * w + left), 4 * ((top + row) * w + left + pw))));
}

for (const group of [0, 1]) test(`a part of each frame, group ${group}`, async () => {
    for (let seed = 200 + group; seed < 224; seed += 2) {
        const some = random(seed), { w, h, colors, frames } = randomGif(some), file = gifOf(w, h, colors, frames), files = [["gif", file]];
        for (const format of ["webp", "png", "avif"]) files.push([format, (await convert(file, { format, quality: 100 })).data]);
        for (const [kind, data] of files) {
            const all = pngScreens((await convert(data, { format: "png" })).data), k = some(all.length);
            // With so many pixels, a part keeps its size. So it has to be exact.
            const shape = { width: 2000 + some(2000), height: 2000 + some(2000), fit: "cover", position: { x: some(11) / 10, y: some(11) / 10 }, dpr: 1 + some(5) / 4 };
            for (const frame of new Set([0, k])) assert((await still(data, frame, shape)).equals(seen(part(all[frame], w, h, shape))), `seed ${seed}: frame ${frame} of ${kind}, ${JSON.stringify(shape)}`);
            const box = { width: 1 + some(w), height: 1 + some(h), fit: "cover", dpr: 1 + some(3) }, one = await convert(data, { ...box, frame: k, format: "png" });
            const like = await convert(await sharp(all[k], { raw: { width: w, height: h, channels: 4 } }).png().toBuffer(), { ...box, format: "png" });
            assert.deepEqual([one.frames, one.width, one.height], [1, like.width, like.height]);
        }
    }
});

test("the first frame can have as many pixels as a still picture", async () => {
    const large = flatFiles.animated(7200, 7200, 2);
    await assert.rejects(convert(large, { width: 90 }), { code: "LIMIT_EXCEEDED" });
    await assert.rejects(convert(large, { width: 90, frame: 1 }), { code: "LIMIT_EXCEEDED" });
    assert.deepEqual([(await convert(large, { width: 90, frame: 0 })).height, (await convert(large, { width: 90, height: 30, fit: "cover", frame: 0 })).height], [90, 30]);
});

test("a turned animation stays turned", async () => {
    const exif = Buffer.from("49492a00080000000100120103000100000006000000" + "00000000", "hex"), frames = [red, blue].map(color => ({ ...whole, rows: plain(9, 7, color) }));
    const files = await Promise.all([png(20, 12, true), png(20, 12)].map(async file => Buffer.from((await convert(file, { lossless: true })).data)));
    const turned = Buffer.concat([animated(20, 12, files), riff("EXIF", exif)]);
    turned[20] |= 8;
    turned.writeUInt32LE(turned.length - 8, 4);
    for (const [file, sides] of [[turned, [12, 20]], [apngOf(9, 7, { frames, chunks: [chunk("eXIf", exif)] }), [7, 9]]]) for (const frame of [0, 1]) {
        const { width, height } = await convert(file, { frame });
        assert.deepEqual([width, height], sides);
        // `position` means the picture as somebody sees it.
        const all = pngScreens((await convert(file, { format: "png" })).data), shape = { width: 3000, height: 2000, fit: "cover", position: { x: 1, y: 0.2 } };
        assert((await still(file, frame, shape)).equals(seen(part(all[frame], ...sides, shape))));
    }
});

test("nobody reads what comes after the frame", async () => {
    const { w, h, colors, frames } = randomGif(random(5), { opaque: true }), one = gifOf(w, h, colors, frames.slice(0, 1)), long = gifOf(w, h, colors, frames), files = [[long, one.length + 20]];
    for (const format of ["webp", "png"]) { const { data } = await convert(movie(), { format }); files.push([data, data.length - 9]); }
    for (const [file, end] of files) {
        const expected = await convert(file, { frame: 0 }), cut = file.subarray(0, end);
        await assert.rejects(convert(cut), { code: "DECODE_FAILED" });
        assert.deepEqual(await convert(cut, { frame: 0 }), expected);
    }
    // More frames than an animation can have
    const many = gifOf(4, 4, [[9, 9, 9], [200, 30, 30], [20, 30, 200]], Array(70000).fill({ x: 0, y: 0, w: 4, h: 4, indices: Array(16).fill(2), delay: 1, gone: 1 }));
    await assert.rejects(convert(many), { code: "LIMIT_EXCEEDED" });
    assert.equal((await convert(many, { frame: 0 })).frames, 1);
    // More pixels than all frames of an AVIF file can have
    const large = flatMovie.gif(1500, 1500, Array.from({ length: 30 }, (_, i) => ({ x: 0, y: 0, w: 1500, h: 1500, other: i % 2 }))), avif = (await convert(large, { format: "avif" })).data;
    await assert.rejects(convert(avif, { width: 20 }), { code: "LIMIT_EXCEEDED" });
    const [a, b, c] = await Promise.all([0, 1, 2].map(frame => still(avif, frame, { width: 20 })));
    assert(a.equals(c) && !a.equals(b));
});

test("damaged files end with an error or a picture", async () => {
    const some = random(8), files = [movie(), ...await Promise.all(["webp", "png", "avif"].map(async format => Buffer.from((await convert(movie(), { format })).data)))];
    for (let i = 0; i < 400; i++) {
        const file = Buffer.from(files[i % 4]), at = some(Math.min(file.length, some(2) ? 60 : 1e9));
        file[at] = some(256);
        const result = await convert(some(3) ? file : file.subarray(0, some(file.length)), { frame: some(3) }).catch(error => error);
        assert(result.frames === 1 || ["DECODE_FAILED", "LIMIT_EXCEEDED", "UNSUPPORTED_FORMAT", "INVALID_INPUT"].includes(result.code), `${i}: ${result.code} ${result.message}`);
    }
});

test("which numbers are fine", async () => {
    for (const frame of [-1, 0.5, NaN, Infinity, "0", null, true]) await assert.rejects(convert(movie(), { frame }), { code: "INVALID_OPTIONS" });
    await assert.rejects(metadata(movie(), { frame: 0 }), { code: "INVALID_OPTIONS" });
});

test("the first frame can be a light picture", async () => {
    const webp = (await convert(movie())).data;
    for (const file of [movie(), webp]) assert.deepEqual([undefined, 0, 1].map(frame => light(file, { width: 20, frame })), [false, true, false]);
});
