// A JPEG file of a picture without colors only has its brightness. A baseline file always has colors, too, so that every
// program reads it as usual. Both have to show exactly the same.
import assert from "node:assert/strict";
import { test } from "node:test";
import { deflateSync } from "node:zlib";
import sharp from "sharp";
import { convert } from "kotsubu";
import { apngOf, chunk } from "./inputs.mjs";
import { random } from "./screens.mjs";

/** How many components the frame of a JPEG file has */
function components(file) {
    for (let at = 2; ; at += 2 + file.readUInt16BE(at + 2)) if (file[at + 1] === 0xc0 || file[at + 1] === 0xc2) return file[at + 9];
}

/** A PNG file with color(x, y) = [red, green, blue, alpha] */
function picture(w, h, color, chunks) {
    const rows = Buffer.concat(Array.from({ length: h }, (_, y) => Buffer.from([0, ...Array.from({ length: w }, (_, x) => color(x, y)).flat()])));
    return apngOf(w, h, { frames: [{ x: 0, y: 0, w, h, rows, delay: 1, unit: 10, gone: 0, blend: 0 }], chunks });
}

// Both files, and that they show the same
async function both(source, quality, about) {
    const [short, usual] = await Promise.all(["jpeg", "baseline-jpeg"].map(async format => Buffer.from((await convert(source, { format, quality })).data)));
    const [a, b] = await Promise.all([short, usual].map(file => sharp(file).toColourspace("srgb").raw().toBuffer({ resolveWithObject: true })));
    const wide = ({ data, info }) => info.channels === 3 ? data : Buffer.from(Array.from(data, v => [v, v, v]).flat());
    assert(wide(a).equals(wide(b)), `${about}: the files show different pixels`);
    assert.equal(components(usual), 3, `${about}: a baseline file has colors`);
    return { short, usual, count: components(short) };
}

const sizes = [[1, 1], [7, 5], [8, 8], [16, 16], [17, 15], [33, 9], [48, 32], [101, 67], [130, 143], [200, 161]], qualities = [1, 50, 80, 89, 90, 95, 100];
const shades = {
    noise: (x, y, some) => some(256), "a gradient": (x, y) => (2 * x + 3 * y) & 255, text: (x, y) => (x * 7 ^ y * 5) & 8 ? 255 : 0, flat: () => 128, white: () => 255,
};

test("a picture without colors only has brightness", async () => {
    for (const [name, shade] of Object.entries(shades)) for (const [w, h] of sizes) {
        const some = random(w), source = picture(w, h, (x, y) => { const v = shade(x, y, some); return [v, v, v, 255]; });
        for (const quality of qualities) {
            const about = `${name}, ${w} × ${h}, quality ${quality}`, { short, usual, count } = await both(source, quality, about);
            assert.equal(count, 1, about);
            // Progressive files of noise can take a few bytes more than baseline ones.
            assert(short.length < usual.length * (name === "noise" ? 1.01 : 1), `${about}: ${short.length} bytes, and ${usual.length} with colors`);
        }
    }
});

test("a file with one component shows the same as with three, also with weak colors", async () => {
    const found = new Set();
    for (const [w, h] of sizes) for (const far of [1, 2, 3, 8]) {
        const some = random(w + far), source = picture(w, h, () => { const v = some(256), near = () => Math.min(255, Math.max(0, v + some(2 * far + 1) - far)); return [near(), near(), near(), 255]; });
        for (const quality of qualities) found.add((await both(source, quality, `colors up to ${far} from gray, ${w} × ${h}, quality ${quality}`)).count);
    }
    assert.deepEqual([...found].sort(), [1, 3]);
});

test("a single pixel with a color keeps it", async () => {
    for (const [w, h] of sizes) {
        const some = random(h), shade = Array.from({ length: w * h }, () => some(256));
        for (const place of [0, w - 1, w * (h - 1), w * h - 1, some(w * h)]) {
            const source = picture(w, h, (x, y) => y * w + x === place ? [255, 0, 0, 255] : [shade[y * w + x], shade[y * w + x], shade[y * w + x], 255]);
            for (const quality of [80, 95]) assert.equal((await both(source, quality, `pixel ${place}, ${w} × ${h}, quality ${quality}`)).count, 3, `pixel ${place} of ${w} × ${h}, quality ${quality}`);
        }
    }
});

// The profile says what red, green and blue are, so it would be wrong for a file with brightness only.
test("a picture with a color profile always has colors", async () => {
    const profile = await sharp({ create: { width: 1, height: 1, channels: 3, background: "#888" } }).withIccProfile("p3").png().toBuffer().then(file => sharp(file).metadata()).then(({ icc }) => icc);
    const source = picture(40, 30, (x, y) => [5 * x, 5 * x, 5 * x, 255], [chunk("iCCP", Buffer.concat([Buffer.from("p\0\0", "latin1"), deflateSync(profile)]))]);
    const { short, count } = await both(source, 80, "with a profile");
    assert.equal(count, 3);
    assert(short.includes("ICC_PROFILE"));
});
