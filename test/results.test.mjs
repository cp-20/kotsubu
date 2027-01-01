import assert from "node:assert/strict";
import { test } from "node:test";
import sharp from "sharp";
import * as full from "kotsubu";
import * as lite from "kotsubu/lite";
import { flat, heic, movie, png, svg } from "./inputs.mjs";
import { source } from "./memory-cases.mjs";
import { pngScreens } from "./screens.mjs";

const bounds = { width: 17, height: 13 };
const mime = format => format === "svg" ? "image/svg+xml" : "image/" + format;

// These are the display dimensions, including the rotation of the JPEG.
async function check(api, file, kind, w, h, frames) {
    const [width, height] = w * 13 >= h * 17 ? [17, Math.floor(h * 17 / w)] : [Math.floor(w * 13 / h), 13];
    const info = await api.metadata(file, bounds);
    assert.deepEqual(info, {
        format: kind, contentType: mime(kind), byteLength: file.byteLength, frames,
        originalWidth: w, originalHeight: h, width, height,
    });
    const original = { action: "original", data: new Uint8Array(file), format: kind, contentType: mime(kind) };
    const kept = kind === "svg" ? await api.optimize(file, { format: "svg" }) : original;
    for (const target of ["webp", "jpeg", "baseline-jpeg", "png", ...api === full ? ["avif"] : []]) {
        const format = target === "baseline-jpeg" ? "jpeg" : target;
        const options = { ...bounds, format: target };
        if (frames > 1 && format === "jpeg") {
            await assert.rejects(api.convert(file, options), { code: "UNSUPPORTED_CONVERSION" });
            assert.deepEqual(await api.optimize(file, options), original);
            continue;
        }
        const encoded = await api.convert(file, options);
        assert.deepEqual(encoded, { action: "encoded", data: encoded.data, format, contentType: mime(format), width, height, frames });
        assert.deepEqual(await api.metadata(encoded.data), {
            format, contentType: mime(format), byteLength: encoded.data.length,
            originalWidth: width, originalHeight: height, width, height, frames,
        });
        const expected = encoded.data.length < kept.data.length ? encoded : kept;
        assert.deepEqual(await api.optimize(file, options), expected);
    }
}

test("the three functions agree on bounds, frames, media types and the shortest file", async () => {
    const still = png(37, 23, true), moving = flat.movie(37, 23, 3);
    for (const api of [full, lite]) {
        await check(api, still, "png", 37, 23, 1);
        await check(api, source("turnedJpeg", 37, 23), "jpeg", 23, 37, 1);
        await check(api, source("bmp", 37, 23), "bmp", 37, 23, 1);
        await check(api, flat.tiff(37, 23), "tiff", 37, 23, 1);
        await check(api, svg, "svg", 30, 20, 1);
        await check(api, moving, "gif", 37, 23, 3);
        await check(api, flat.animated(37, 23, 3), "webp", 37, 23, 3);
        await check(api, source("pngMovie", 37, 23), "png", 37, 23, 3);
    }
    for (const [file, frames] of [[still, 1], [moving, 3]]) {
        const { data } = await full.convert(file, { format: "avif" });
        await check(full, data, "avif", 37, 23, frames);
        for (const call of [lite.metadata, lite.convert, lite.optimize])
            await assert.rejects(call(data), { code: "UNSUPPORTED_FORMAT" });
    }
});

test("the full entry reads the rotated primary HEIC image and lite refuses it", async () => {
    await check(full, heic, "heic", 40, 64, 1);
    for (const call of [lite.convert, lite.optimize, lite.metadata])
        await assert.rejects(call(heic), { code: "UNSUPPORTED_FORMAT" });
});

test("all actions return independent bytes that survive other calls", async () => {
    for (const [action, file, options] of [
        ["encoded", png(60, 40), bounds], ["original", movie(), {}], ["svg", svg, { format: "svg" }],
    ]) {
        const input = new Uint8Array(file);
        const a = await full.optimize(input, options);
        assert.equal(a.action, action);
        assert.equal(Object.getPrototypeOf(a.data), Uint8Array.prototype);
        assert.notEqual(a.data.buffer, input.buffer);
        const saved = a.data.slice();
        input.fill(0);
        const b = await full.optimize(file, options);
        assert.notEqual(a.data.buffer, b.data.buffer);
        b.data.fill(0);
        await full.convert(png(400, 320, true));
        assert.deepEqual(a.data, saved);
    }
});

test("both JPEG encoders composite on white and switch sampling at quality 90", async () => {
    // Only a progressive file shows a coarse picture early, but it has more headers.
    for (const [format, side, marker] of [["jpeg", 16, 0xc0], ["jpeg", 160, 0xc2], ["baseline-jpeg", 16, 0xc0], ["baseline-jpeg", 160, 0xc0]]) {
        for (const quality of [89, 90, 100]) {
            const result = await full.convert(flat.png(side, side), { format, quality });
            const frame = result.data.findIndex((c, i, bytes) => bytes[i - 1] === 255 && (c === 0xc0 || c === 0xc2));
            assert.equal(result.data[frame], marker);
            // Without colors there is nothing to reduce, see gray-jpeg.test.mjs.
            assert.equal(result.data[frame + 10], format === "jpeg" || quality >= 90 ? 0x11 : 0x22);
            const { data: colored } = await full.convert(png(side, side), { format, quality });
            const other = colored.findIndex((c, i, bytes) => bytes[i - 1] === 255 && (c === 0xc0 || c === 0xc2));
            assert.equal(colored[other], marker);
            assert.equal(colored[other + 10], quality < 90 ? 0x22 : 0x11);
            const { data } = await full.convert(result.data, { format: "png" });
            const [pixels] = pngScreens(data);
            assert(pixels.every(x => x >= 254));
        }
    }
});

test("the caller can choose the size of the colors in JPEG files at each quality", async () => {
    const photo = (await full.convert(png(160, 120, true), { format: "jpeg", quality: 95 })).data;
    // From pixels, and from planes of a photo with the same size and with half of it
    for (const [file, width] of [[png(160, 120, true)], [photo], [photo, 80], [svg]]) for (const format of ["jpeg", "baseline-jpeg"]) for (const quality of [30, 89, 90, 100]) {
        const run = async colors => {
            const data = Buffer.from((await full.convert(file, { format, quality, width, colors })).data), { chromaSubsampling } = await sharp(data).metadata();
            return [data, chromaSubsampling];
        };
        const [[usual], [simple, halved], [fine, whole]] = await Promise.all(["auto", "simple", "fine"].map(run)), what = `${format}, quality ${quality}, width ${width}`;
        assert.deepEqual([halved, whole], ["4:2:0", "4:4:4"], what);
        // This photo has a color for each pixel.
        assert.deepEqual(usual, quality < 90 ? simple : fine, what);
        if (file !== svg) assert(simple.length < fine.length, what);
    }
});

test("a JPEG file with one color for 2 × 2 pixels keeps that from quality 90 on, unless it gets smaller", async () => {
    const [shared, whole] = await Promise.all(["4:2:0", "4:4:4"].map(chromaSubsampling => sharp(png(161, 120, true)).removeAlpha().jpeg({ quality: 92, chromaSubsampling }).toBuffer()));
    const turned = await sharp(shared).keepMetadata().withMetadata({ orientation: 6 }).jpeg({ quality: 92, chromaSubsampling: "4:2:0" }).toBuffer();
    for (const [file, width, same] of [[shared, undefined, true], [shared, 161, true], [turned, undefined, true], [shared, 80, false], [whole, undefined, false]])
        for (const format of ["jpeg", "baseline-jpeg"]) for (const quality of [90, 100]) for (const effort of ["fast", "balanced"]) {
            const run = async colors => Buffer.from((await full.convert(file, { format, quality, width, effort, colors })).data);
            const [usual, simple, fine] = await Promise.all(["auto", "simple", "fine"].map(run));
            assert.equal((await sharp(fine).metadata()).chromaSubsampling, "4:4:4");
            assert.deepEqual(usual, same ? simple : fine, `${format}, quality ${quality}, width ${width}, ${effort}`);
        }
});

// The first frame of a result can be smaller than the canvas. A viewer that begins with the background color would show it around that.
test("lossless WebP keeps every frame, and its background is transparent", async () => {
    const file = flat.animated(32, 18, 3);
    Buffer.from([37, 48, 59, 255]).copy(file, file.indexOf("ANIM") + 8);
    const { data } = await full.convert(file, { quality: 100 });
    const output = Buffer.from(data);
    const start = output.indexOf("ANIM") + 8;
    assert.deepEqual(output.subarray(start, start + 4), Buffer.alloc(4));
    let count = 0;
    for (let i = 12; i < output.length;) {
        if (output.toString("ascii", i, i + 4) === "ANMF") {
            assert.equal(output.toString("ascii", i + 24, i + 28), "VP8L");
            count++;
        }
        const size = output.readUInt32LE(i + 4);
        i += 8 + size + (size & 1);
    }
    assert.equal(count, 3);
});

test("faint steps of a drawing stay in an AVIF file", async () => {
    // Light gray squares on white. With a strong filter between blocks, their edges are blurred, because they look like errors of the blocks.
    const side = 256, pixels = Buffer.alloc(3 * side * side, 255), gray = [0xf1, 0xf2, 0xfe];
    for (let i = 0; i < side * side; i++) if ((i % side >> 6) + (i >> 14) & 1) pixels.set(gray, 3 * i);
    const drawing = await sharp(pixels, { raw: { width: side, height: side, channels: 3 } }).png().toBuffer();
    for (const quality of [50, 55, 60, 70]) {
        const result = await full.convert(drawing, { format: "avif", quality }), shown = await sharp(Buffer.from(result.data)).removeAlpha().raw().toBuffer();
        const wrong = pixels.reduce((sum, v, i) => sum + Math.abs(shown[i] - v), 0) / pixels.length;
        assert(wrong < 0.4, `Q${quality}: ${wrong.toFixed(2)} levels`);
    }
});

test("an empty page in a JPEG file becomes a lossless WebP file", async () => {
    const width = 1000, height = 1400, pixels = Buffer.alloc(3 * width * height, 255), type = f => Buffer.from(f.data).toString("latin1", 12, 16);
    const page = () => sharp(pixels, { raw: { width, height, channels: 3 } }).jpeg({ quality: 90 }).toBuffer();
    const empty = await page(), made = await full.convert(empty, { width: 360 }), lossy = await full.convert(empty, { width: 360, lossless: false });
    assert.equal(type(made), "VP8L");
    assert.ok(made.data.length < 100, `${made.data.length} bytes`);
    assert.equal(type(lossy), "VP8 ");
    // A large one takes longer, so it needs more time than usual.
    assert.equal(type(await full.convert(empty, { width: 1000 })), "VP8 ");
    for (const more of [{ cpuMs: 30 }, { effort: "small" }]) assert.equal(type(await full.convert(empty, { width: 1000, ...more })), "VP8L");
    const shown = await sharp(Buffer.from(made.data)).raw().toBuffer();
    assert.ok(shown.every(v => v === 255));
    // With a picture in it, it stays lossy.
    for (let y = 300; y < 800; y++) for (let x = 200; x < 800; x++) for (let c = 0; c < 3; c++) pixels[3 * (y * width + x) + c] = 128 + 60 * Math.sin(x / 9 + c) + 60 * Math.sin(y / 7);
    assert.equal(type(await full.convert(await page(), { width: 360 })), "VP8 ");
});
