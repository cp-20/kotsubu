import assert from "node:assert/strict";
import { test } from "node:test";
import sharp from "sharp";
import { convert, optimize, KotsubuError } from "kotsubu";
import { movie } from "./inputs.mjs";
import { enough } from "../src/engine/options.mjs";

// Smooth hills with some noise, or flat areas with a few sharp edges
function pixels(width, height, noise, flat) {
    const data = Buffer.alloc(3 * width * height);
    let seed = 1;
    for (let i = 0; i < data.length; i++) {
        seed = Math.imul(seed, 1103515245) + 12345 >>> 0;
        const at = Math.floor(i / 3), x = at % width, y = Math.floor(at / width);
        data[i] = flat ? (x % 90 < 45) === (y % 70 < 35) ? 240 - 60 * (i % 3) : 40 + (seed >>> 24) % (noise + 1)
            : 110 + 50 * Math.sin(x / 19 + i % 3) + 40 * Math.cos(y / 23) + (seed >>> 24) % (noise + 1);
    }
    return sharp(data, { raw: { width, height, channels: 3 } });
}
const same = (a, b) => Buffer.compare(Buffer.from(a.data), Buffer.from(b.data)) === 0;

test("quality auto gives a still WebP picture one of the qualities from 50 to the usual one", async () => {
    const found = new Set();
    for (const [noise, flat] of [[0, true], [12, false], [60, false]]) {
        const picture = pixels(400, 300, noise, flat);
        for (const file of [await picture.clone().png().toBuffer(), await picture.clone().jpeg({ quality: 95 }).toBuffer()]) {
            const auto = await convert(file, { quality: "auto", lossless: false });
            let quality = 50;
            while (quality <= enough.webp && !same(auto, await convert(file, { quality, lossless: false }))) quality++;
            assert(quality <= enough.webp, "no quality gives this file");
            found.add(quality);
            assert(same(auto, await convert(file, { quality: "auto", lossless: false })), "the same call gives the same file");
        }
    }
    assert(found.size > 1, "different pictures need different qualities");
});

test("everything else gets a quality that is enough for nearly all pictures", async () => {
    const file = await pixels(200, 150, 20).png().toBuffer();
    for (const format of ["jpeg", "baseline-jpeg", "avif"])
        assert(same(await convert(file, { format, quality: "auto" }), await convert(file, { format, quality: enough[format] })), format);
    assert(same(await convert(file, { format: "png", quality: "auto" }), await convert(file, { format: "png" })));
    assert(same(await convert(movie(), { quality: "auto" }), await convert(movie(), { quality: enough.webp })));
    const small = await pixels(40, 40, 20).png().toBuffer();
    assert(same(await convert(small, { quality: "auto" }), await convert(small, { quality: enough.webp })), "a small picture says too little");
});

test("quality auto goes with the other options", async () => {
    const source = pixels(300, 200, 9), file = await source.clone().png().toBuffer(), exact = await convert(file, { quality: "auto", lossless: true });
    assert(Buffer.compare(await sharp(Buffer.from(exact.data)).removeAlpha().raw().toBuffer(), await source.clone().raw().toBuffer()) === 0);
    assert((await convert(file, { quality: "auto", effort: "small", width: 150 })).width === 150);
    assert((await optimize(file, { quality: "auto" })).data.length <= file.length);
    for (const quality of ["Auto", "best", "80", ["auto"], ""])
        await assert.rejects(convert(file, { quality }), error => error instanceof KotsubuError && error.code === "INVALID_OPTIONS");
});
