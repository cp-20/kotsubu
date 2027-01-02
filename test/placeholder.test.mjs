// placeholder(): a picture that is short enough for HTML, has the size and the shape of the real one, and looks like it from far away
import assert from "node:assert/strict";
import { test } from "node:test";
import sharp from "sharp";
import { convert, KotsubuError, placeholder } from "kotsubu";
import * as lite from "kotsubu/lite";
import * as webp from "kotsubu/webp";
import * as avif from "kotsubu/avif";
import { createKotsubu, createPlaceholder } from "kotsubu/custom";
import jpeg from "kotsubu/read/jpeg";
import writeJpeg from "kotsubu/write/jpeg";
import { heic, movie, png, svg } from "./inputs.mjs";
import { others, profileWith, withProfile } from "./properties/profiles.mjs";
import { random } from "./screens.mjs";

const start = "data:image/webp;base64,";
async function open({ dataURL }) {
    assert(dataURL.startsWith(start) && dataURL.length <= 260, `${dataURL.length} characters`);
    const { data, info } = await sharp(Buffer.from(dataURL.slice(start.length), "base64")).ensureAlpha().raw().toBuffer({ resolveWithObject: true });
    assert(info.width <= 64 && info.height <= 64 && info.width * info.height <= 210, `${info.width} x ${info.height}`);
    return Object.assign(data, { w: info.width, h: info.height });
}
const file = (w, h, pixel, channels = 3) => sharp(Buffer.from(Array.from({ length: w * h }, (_, i) => pixel(i % w, Math.floor(i / w))).flat()), { raw: { width: w, height: h, channels } }).png().toBuffer();
const at = (p, x, y) => [...p.subarray(4 * (y * p.w + x), 4 * (y * p.w + x) + 4)];
const near = (a, b, most, what) => assert(a.every((v, i) => Math.abs(v - b[i]) <= most), `${what}: ${a} instead of ${b}`);

test("the size is that of convert(), and the small picture has its shape", async () => {
    const some = random(7), source = await file(900, 500, (x, y) => [x / 4, y / 2, 90]);
    const all = [{}, { width: 300 }, { height: 77 }, { width: 400, dpr: 2 }, { width: 2000 }, { width: 50, height: 10, fit: "cover" }, { width: 10, height: 2000, fit: "cover", position: { x: 1 } }, { width: 8192, height: 1, fit: "cover" }];
    for (let i = 0; i < 20; i++) all.push({ width: 1 + some(1200), height: 1 + some(1200), ...some(2) && { fit: "cover", position: { x: some(11) / 10, y: some(11) / 10 } } });
    for (const options of all) {
        const shown = await placeholder(source, options), { width, height } = await convert(source, options), small = await open(shown), name = JSON.stringify(options);
        assert.deepEqual([shown.width, shown.height], [width, height], name);
        // A side is rounded to a whole pixel, and never below one.
        const along = Math.max(small.w, small.h), across = Math.min(small.w, small.h), shape = Math.min(width, height) / Math.max(width, height);
        assert(Math.abs(across - along * shape) <= 1.1, `${name}: ${small.w} x ${small.h} for ${width} x ${height}`);
    }
});

test("colors are where they are in the picture", async () => {
    const corners = [[220, 30, 30], [30, 160, 60], [40, 60, 200], [240, 210, 40]], source = await file(400, 300, (x, y) => corners[(x >= 200) + 2 * (y >= 150)]);
    for (const api of [{ placeholder }, lite, webp]) {
        const shown = await api.placeholder(source), small = await open(shown);
        for (const [i, color] of corners.entries()) near(at(small, i % 2 * (small.w - 1), (i >> 1) * (small.h - 1)), [...color, 255], 12, `corner ${i}`);
        near([1, 3, 5].map(i => parseInt(shown.color.slice(i, i + 2), 16)), [133, 115, 83], 2, "average");
        assert.match(shown.color, /^#[\da-f]{6}$/);
    }
    // The part that fit: "cover" keeps
    const left = await open(await placeholder(source, { width: 50, height: 100, fit: "cover", position: { x: 0 } }));
    near(at(left, left.w - 1, 0), [...corners[0], 255], 12, "the left part");
});

test("transparent pictures stay transparent, and hidden colors don't count", async () => {
    const source = await file(120, 90, x => x < 60 ? [0, 255, 0, 0] : [200, 20, 20, 255], 4), shown = await placeholder(source), small = await open(shown);
    assert.equal(at(small, 0, 0)[3], 0);
    near(at(small, small.w - 1, 0), [200, 20, 20, 255], 12, "the visible half");
    assert.equal(shown.color, "#c81414");
    // An edge, a shadow or glass
    const glass = await open(await placeholder(await file(60, 40, () => [40, 90, 200, 128], 4)));
    near(at(glass, 0, 0), [40, 90, 200, 128], 43, "half transparent");
    const nothing = await placeholder(await file(50, 50, () => [9, 9, 9, 0], 4));
    assert((await open(nothing)).every((v, i) => i % 4 < 3 || v === 0));
    assert.equal(nothing.color, "#000000");
});

test("the first frame, or another one", async () => {
    const frames = [[255, 0, 0], [0, 0, 255]].map(color => Buffer.from(Array(40 * 30).fill(color).flat()));
    const source = await sharp(Buffer.concat(frames), { raw: { width: 40, height: 60, channels: 3, pageHeight: 30 } }).gif({ delay: [90, 90] }).toBuffer();
    assert.deepEqual([(await placeholder(source)).color, (await placeholder(source, { frame: 1 })).color], ["#ff0000", "#0000ff"]);
    await open(await placeholder(movie()));
});

test("noise and strange shapes fit, too", async () => {
    const some = random(3), noise = channels => () => Array.from({ length: channels }, () => some(256));
    for (const [w, h] of [[1, 1], [2, 3], [64, 64], [12, 9], [500, 1], [1, 900], [3000, 7], [700, 500]]) for (const channels of [3, 4]) {
        const source = await file(w, h, noise(channels), channels), shown = await placeholder(source);
        assert.deepEqual([shown.width, shown.height], [w, h]);
        await open(shown);
        assert.deepEqual(await placeholder(source), shown);
    }
});

test("every format", async () => {
    for (const source of [png(), svg, heic]) {
        const shown = await placeholder(source), { width, height } = await convert(source, {});
        assert.deepEqual([shown.width, shown.height], [width, height]);
        await open(shown);
    }
    for (const format of ["jpeg", "webp", "avif"]) await open(await placeholder((await convert(png(), { format })).data));
});

test("the colors of phones become sRGB", async () => {
    for (const name of ["Display P3", "Rec. 2020"]) for (const color of [[200, 100, 60], [20, 160, 70], [240, 240, 240], [0, 0, 0], [250, 20, 10]]) {
        const source = withProfile(await file(60, 40, () => color), profileWith(others[name])), right = [...(await sharp(source).toColorspace("srgb").raw().toBuffer()).subarray(0, 3)], small = await open(await placeholder(source));
        if (color[0] === 200) assert(right.some((v, i) => Math.abs(v - color[i]) > 8), "other numbers");
        near(at(small, 0, 0).slice(0, 3), right, 4, `${name}, ${color}`);
    }
});

test("errors", async () => {
    const fails = (promise, code) => assert.rejects(promise, error => error instanceof KotsubuError && error.code === code);
    for (const options of [{ quality: 50 }, { format: "webp" }, { lossless: true }, { accept: "image/webp" }, { frame: -1 }, { width: 0 }, { fit: "cover" }, null]) await fails(placeholder(png(), options), "INVALID_OPTIONS");
    await fails(placeholder(new Uint8Array(20)), "UNSUPPORTED_FORMAT");
    await fails(placeholder(png().subarray(0, 60)), "DECODE_FAILED");
    assert.equal(avif.placeholder, undefined);
    await fails(createPlaceholder(createKotsubu([jpeg, writeJpeg]))(png()), "UNSUPPORTED_FORMAT");
});
