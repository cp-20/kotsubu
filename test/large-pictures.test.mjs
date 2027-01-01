// JPEG files with more pixels or longer sides than others can have: only for results of at most half the size
import assert from "node:assert/strict";
import { test } from "node:test";
import { convert, metadata } from "kotsubu";
import sharp from "sharp";
import { flatJpeg } from "./inputs.mjs";

const forms = { baseline: {}, "4:4:4": { sampling: [[1, 1], [1, 1], [1, 1]] }, gray: { sampling: [[1, 1]] }, progressive: { progressive: true }, alone: { alone: true }, "4:2:2": { sampling: [[2, 1], [1, 1], [1, 1]] }, upright: { sampling: [[1, 2], [1, 1], [1, 1]] } };
const refused = { code: "LIMIT_EXCEEDED" }, half = { ...refused, message: /half of its width and height/ };

for (const [name, form] of Object.entries(forms)) test(`a flat picture with 200 megapixels: ${name}`, async () => {
    for (const [w, h, options, size] of [[16320, 12240, { width: 1200 }, [1200, 900]], [12240, 16320, { width: 700, format: "avif" }, [700, 933]], [16384, 3000, { width: 4000, format: "jpeg" }, [4000, 732]], [300, 16384, { width: 100, format: "png" }, [100, 5461]], [8192, 8192, { width: 2000 }, [2000, 2000]]]) {
        const file = flatJpeg(w, h, form), { data, width, height } = await convert(file, options);
        assert.deepEqual([width, height], size, `${w} × ${h}`);
        const { channels } = await sharp(data).stats();
        for (const { min, max } of channels) assert(max - min <= 2, `${w} × ${h} isn't flat: ${min} to ${max}`);
        assert.deepEqual((({ originalWidth, originalHeight }) => [originalWidth, originalHeight])(await metadata(file)), [w, h]);
    }
});

test("where the largest pictures end", async () => {
    for (const [w, h, options] of [[16385, 100, { width: 64 }], [100, 16385, { height: 64 }], [16384, 12801, { width: 64 }], [65535, 65535, { width: 64 }]])
        await assert.rejects(convert(flatJpeg(w, h, {}), options), refused, `${w} × ${h} ${JSON.stringify(options)}`);
    for (const [w, h, options] of [[10000, 400, {}], [10000, 400, { width: 5001 }], [400, 10000, { height: 5001 }], [16320, 12240, {}]])
        await assert.rejects(convert(flatJpeg(w, h, {}), options), half, `${w} × ${h} ${JSON.stringify(options)}`);
    for (const [w, h, options] of [[16384, 12800, { width: 64 }], [10000, 400, { width: 5000 }], [400, 10000, { height: 5000 }], [8192, 400, { width: 8000 }]])
        assert((await convert(flatJpeg(w, h, {}), options)).data.length, `${w} × ${h} ${JSON.stringify(options)}`);
    await assert.rejects(convert(flatJpeg(10000, 400, { lossless: true }), { width: 300 }), refused);
});

test("every width of a panorama", async () => {
    // Each part has its own color, so that a part at the wrong place shows.
    const w = 9000, h = 120, pixels = Buffer.alloc(3 * w * h).map((_, i) => { const x = Math.floor(i / 3) % w; return [x / 36, 255 - x / 36, 128][i % 3]; });
    for (const chromaSubsampling of ["4:2:0", "4:4:4"]) {
        const file = await sharp(pixels, { raw: { width: w, height: h, channels: 3 } }).jpeg({ quality: 95, chromaSubsampling }).toBuffer();
        for (let width = 75; width <= 4500; width = Math.ceil(width * 1.19)) for (const format of ["webp", "png"]) {
            const { data } = await convert(file, { width, format }), { data: p, info } = await sharp(data).removeAlpha().raw().toBuffer({ resolveWithObject: true });
            let most = 0;
            for (let x = 2; x < width - 2; x++) { const at = 3 * ((info.height >> 1) * info.width + x), color = (x + .5) / width * 250; most = Math.max(most, Math.abs(p[at] - color), Math.abs(p[at + 1] - 255 + color)); }
            assert(most < 9, `${chromaSubsampling} to ${width} as ${format}: ${most}`);
        }
    }
});

test("a part of a panorama, also behind its first 8192 pixels", async () => {
    const w = 9000, h = 120, pixels = Buffer.alloc(3 * w * h).map((_, i) => { const x = Math.floor(i / 3) % w; return [x / 36, 255 - x / 36, 128][i % 3]; });
    for (const [chromaSubsampling, progressive] of [["4:2:0", false], ["4:4:4", false], ["4:2:0", true]]) {
        const file = await sharp(pixels, { raw: { width: w, height: h, channels: 3 } }).jpeg({ quality: 95, chromaSubsampling, progressive }).toBuffer();
        for (const at of [0, 0.3, 0.97, 1]) for (const [width, height] of [[240, 60], [200, 40], [60, 60], [1000, 30], [13, 15]]) {
            const { data, ...sides } = await convert(file, { width, height, fit: "cover", position: { x: at }, format: "png" }), part = Math.min(w, h * width / height), left = (w - part) * at;
            assert.deepEqual([sides.width, sides.height], [width, height]);
            const { data: p } = await sharp(data).removeAlpha().raw().toBuffer({ resolveWithObject: true });
            for (let x = 0; x < width; x++) {
                const i = 3 * ((height >> 1) * width + x), color = (left + (x + .5) / width * part) / 36;
                assert(Math.abs(p[i] - color) < 5 && Math.abs(p[i + 1] - 255 + color) < 5, `${chromaSubsampling} to ${width} × ${height} at ${at}, column ${x}: ${p[i]}, not ${color}`);
            }
        }
    }
    // The limit is about the part that stays.
    await assert.rejects(convert(flatJpeg(10000, 400, {}), { width: 300, height: 300, fit: "cover" }), half);
});
