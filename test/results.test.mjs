import assert from "node:assert/strict";
import { test } from "node:test";
import * as full from "kotsubu";
import * as lite from "kotsubu/lite";
import { colors, depth, fromStream, heif, rotated, size } from "../native/test/readers/writers/heif.mjs";
import { flat, movie, png, svg } from "./inputs.mjs";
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
    // One solid red 64 × 40 frame, encoded by x265 with ctu=32 and info=0.
    const hevc = Buffer.from("AAAAAUABDAH//wFgAAADAJAAAAMAAAMAHpWYCQAAAAFCAQEBYAAAAwCQAAADAAADAB6gIIKWWVmuTK8BaAgAAAMACAAAAwAIQAAAAAFEAcFz0IkAAAEoAa8TgPUko//klR/9heeHrue/cVVuyskdcXA=", "base64");
    const { data, decoder } = fromStream(hevc, 1, 8);
    const file = heif([{ type: "hvc1", data, properties: [
        size(64, 40), depth(3, 8), colors(1, 13, 6, false), decoder, rotated(1),
    ] }], "heic");
    await check(full, file, "heic", 40, 64, 1);
    for (const call of [lite.convert, lite.optimize, lite.metadata])
        await assert.rejects(call(file), { code: "UNSUPPORTED_FORMAT" });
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
    for (const [format, marker] of [["jpeg", 0xc2], ["baseline-jpeg", 0xc0]]) {
        for (const quality of [89, 90, 100]) {
            const result = await full.convert(flat.png(16, 16), { format, quality });
            const frame = result.data.findIndex((c, i, bytes) => bytes[i - 1] === 255 && (c === 0xc0 || c === 0xc2));
            assert.equal(result.data[frame], marker);
            assert.equal(result.data[frame + 10], quality < 90 ? 0x22 : 0x11);
            const { data } = await full.convert(result.data, { format: "png" });
            const [pixels] = pngScreens(data);
            assert(pixels.every(x => x >= 254));
        }
    }
});

test("lossless WebP keeps every frame and passes on the background color", async () => {
    const file = flat.animated(32, 18, 3), color = Buffer.from([37, 48, 59, 255]);
    color.copy(file, file.indexOf("ANIM") + 8);
    const { data } = await full.convert(file, { quality: 100 });
    const output = Buffer.from(data);
    const start = output.indexOf("ANIM") + 8;
    assert.deepEqual(output.subarray(start, start + 4), color);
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
