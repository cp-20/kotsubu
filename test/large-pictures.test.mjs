// Still pictures with many pixels or long sides. JPEG files can have the most, but only for results of at most half the size
import assert from "node:assert/strict";
import { test } from "node:test";
import { deflateSync } from "node:zlib";
import { convert, metadata } from "kotsubu";
import sharp from "sharp";
import { colors, depth, fromStream, grid, heif, size } from "../native/test/readers/writers/heif.mjs";
import { chunk, flatJpeg, hevc } from "./inputs.mjs";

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

for (const kind of ["png", "webp", "tiff", "avif"]) test(`every width and height of a long ${kind} picture`, async () => {
    const long = 9000, short = 90, pixels = Buffer.alloc(3 * long * short).map((_, i) => { const x = Math.floor(i / 3) % long; return [x / 36, 255 - x / 36, 128][i % 3]; });
    const wide = () => sharp(pixels, { raw: { width: long, height: short, channels: 3 } }), options = { webp: { quality: 95 }, avif: { quality: 90, effort: 0 }, tiff: { compression: "deflate" } }[kind];
    for (const [side, file] of [["width", await wide().toFormat(kind, options).toBuffer()], ["height", await wide().rotate(90).toFormat(kind, options).toBuffer()]]) for (const size of [30, 449, 2250, 4500, 4501, 8192]) {
        const { data } = await convert(file, { [side]: size, format: "png" }), { data: p, info } = await sharp(data).removeAlpha().raw().toBuffer({ resolveWithObject: true });
        assert.equal(info[side], size);
        let most = 0;
        for (let at = 2; at < size - 2; at++) { const i = 3 * (side === "width" ? (info.height >> 1) * info.width + at : at * info.width + (info.width >> 1)), color = (at + .5) / size * 250; most = Math.max(most, Math.abs(p[i] - color), Math.abs(p[i + 1] - 255 + color)); }
        assert(most < 9, `${side} ${size}: ${most}`);
    }
});

for (const kind of ["png", "webp", "tiff", "avif"]) test(`a part of a long ${kind} picture, also if the part is long`, async () => {
    const w = 15000, h = 150, pixels = Buffer.alloc(3 * w * h).map((_, i) => { const x = Math.floor(i / 3) % w; return [x / 60, 255 - x / 60, 128][i % 3]; });
    const options = { webp: { quality: 95 }, avif: { quality: 90, effort: 0 }, tiff: { compression: "deflate" } }[kind];
    const wide = await sharp(pixels, { raw: { width: w, height: h, channels: 3 } }).toFormat(kind, options).toBuffer(), tall = await sharp(pixels, { raw: { width: w, height: h, channels: 3 } }).rotate(90).toFormat(kind, options).toBuffer();
    for (const at of [0, 0.7, 1]) for (const [long, short] of [[240, 60], [60, 60], [1500, 20], [7500, 150], [7000, 80], [8000, 75], [13, 15]]) for (const upright of [false, true]) {
        const box = upright ? { width: short, height: long, position: { y: at } } : { width: long, height: short, position: { x: at } };
        const { data, ...sides } = await convert(upright ? tall : wide, { ...box, fit: "cover", format: "png" }), part = Math.min(w, h * long / short), left = (w - part) * at;
        assert.deepEqual([sides.width, sides.height], [box.width, box.height]);
        const { data: p } = await sharp(data).removeAlpha().raw().toBuffer({ resolveWithObject: true });
        for (let i = 2; i < long - 2; i++) {
            const k = 3 * (upright ? i * short + (short >> 1) : (short >> 1) * long + i), color = (left + (i + .5) / long * part) / 60;
            assert(Math.abs(p[k] - color) < 8 && Math.abs(p[k + 1] - 255 + color) < 8, `${JSON.stringify(box)}, ${i}: ${p[k]}, not ${color}`);
        }
    }
});

// Two or four rows with the average or Paeth are decoded together, once all of them are there. So they have to fit into the window,
// also where the decompressor stops right at its end, as it does without compression.
test("rows of a PNG file that are as long as possible, with each filter", async () => {
    const paeth = (a, b, c) => { const p = a + b - c, x = Math.abs(p - a), y = Math.abs(p - b), z = Math.abs(p - c); return x <= y && x <= z ? a : y <= z ? b : c; };
    const above = [() => 0, a => a, (a, b) => b, (a, b) => a + b >> 1, paeth], h = 9;
    for (const w of [16383, 16384]) for (const [step, depth, type] of [[3, 8, 2], [4, 8, 6], [8, 16, 6]]) {
        const size = w * step, pixels = Buffer.alloc(size * h).map((_, i) => (i % size) * 7 + Math.floor(i / size) * 31 + (i * i >> 9) % 5);
        const head = Buffer.alloc(13); head.writeUInt32BE(w); head.writeUInt32BE(h, 4); head[8] = depth; head[9] = type;
        let first;
        for (const [filter, add] of above.entries()) for (const level of [0, 1]) {
            const rows = Buffer.alloc((size + 1) * h, filter);
            for (let y = 0; y < h; y++) for (let i = 0; i < size; i++) {
                const at = y * size + i, left = i >= step, up = y > 0;
                rows[y * (size + 1) + 1 + i] = pixels[at] - add(left ? pixels[at - step] : 0, up ? pixels[at - size] : 0, left && up ? pixels[at - size - step] : 0);
            }
            const file = Buffer.concat([Buffer.from("89504e470d0a1a0a", "hex"), chunk("IHDR", head), chunk("IDAT", deflateSync(rows, { level })), chunk("IEND")]);
            const { data } = await convert(file, { width: 2048, format: "png" });
            first ??= data;
            assert.deepEqual(data, first, `${w} pixels with ${step} bytes, filter ${filter}, level ${level}`);
        }
    }
});

test("a long HEIC picture, also for results of more than half the size", async () => {
    const { data, decoder } = fromStream(hevc, 1, 8), shared = [depth(3, 8), colors(1, 13, 6, false)], tiles = Array.from({ length: 256 }, (_, i) => i + 2);
    const file = heif([{ type: "grid", data: grid(1, 256, 16384, 40), properties: [size(16384, 40), ...shared], uses: { dimg: tiles } },
        ...tiles.map(() => ({ type: "hvc1", data, properties: [size(64, 40), ...shared, decoder], hidden: true }))], "heic");
    for (const width of [300, 5000, 8192]) {
        const result = await convert(file, { width, format: "png" }), { channels: [red, green, blue] } = await sharp(result.data).stats();
        assert.equal(result.width, width);
        assert(red.min > 250 && green.max < 5 && blue.max < 5, `${width}: it isn't red`);
    }
    await assert.rejects(convert(file), refused);
});
