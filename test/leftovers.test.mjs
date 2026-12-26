// Damaged files may give an error or any picture, but never something of a picture that was converted before.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { crc32, deflateSync } from "node:zlib";
import { createAPI } from "../dist/api.mjs";
import { instantiate } from "../dist/engine/modules.mjs";
import rasterFactory from "../dist/wasm/raster.mjs";
import { animated, apng, png, tiff } from "./inputs.mjs";

const module = new WebAssembly.Module(readFileSync(new URL("../dist/wasm/raster.wasm", import.meta.url)));
// `loads` counts the instances. Don't keep the old ones: a large one has many megabytes.
function fresh() {
    const { convert } = createAPI({ core: async () => {
        convert.loads++;
        return convert.instance = await instantiate(rasterFactory, module);
    } });
    return Object.assign(convert, { loads: 0 });
}
const run = (convert, file, options) => convert(file, options).then(({ data }) => Buffer.from(data), ({ code }) => code);
const settings = [{ format: "png" }, { format: "png", width: 75 }, { quality: 80 }, { width: 31, quality: 60 }, { format: "baseline-jpeg", width: 100 }];

// The same numbers in each run
let state = 1;
const random = n => (state = state * 48271 % 2147483647) % n;

const [W, H] = [150, 110];
// Waves with a little noise, or areas of a few colors with specks, since most of a file for areas alone is its head.
// The seed changes all colors.
function picture(seed, colors = 0) {
    const pixels = Buffer.alloc(4 * W * H);
    for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
        const at = 4 * (W * y + x), area = seed + (x >> 4) + 3 * (y >> 4) + (colors && !random(12));
        const wave = i => 128 + 100 * Math.sin((x * (i + 1) + y * (3 - i)) / 17 + seed * (i + 2)) + random(20);
        for (let i = 0; i < 3; i++) pixels[at + i] = colors ? (area % colors) * (37 + 50 * i + 11 * seed) : wave(i);
        pixels[at + 3] = 255;
    }
    return pixels;
}

const pngOf = pixels => apng(W, H, [pixels], [[0, 1]], 0);

// Codes with 9 bits. A clear code comes before the table needs more.
function gif(frames) {
    const u16 = n => [n & 255, n >> 8], bytes = [...Buffer.from("GIF89a"), ...u16(W), ...u16(H), 0xf7, 0, 0];
    for (let i = 0; i < 256; i++) bytes.push(i, i * 7, 255 - i);
    for (const pixels of frames) {
        const data = [];
        let value = 0, bits = 0;
        const put = code => { for (value |= code << bits, bits += 9; bits >= 8; bits -= 8, value >>= 8) data.push(value & 255); };
        for (let i = 0; i < W * H; i++) {
            if (i % 250 === 0) put(256);
            put(pixels[4 * i]);
        }
        put(257);
        data.push(value);
        bytes.push(0x21, 0xf9, 4, 4, 5, 0, 0, 0, 0x2c, 0, 0, 0, 0, ...u16(W), ...u16(H), 0, 8);
        for (let i = 0; i < data.length; i += 255) bytes.push(Math.min(255, data.length - i), ...data.slice(i, i + 255));
        bytes.push(0);
    }
    return Buffer.from([...bytes, 0x3b]);
}

const rgb = pixels => Buffer.from(pixels.filter((_, i) => i % 4 < 3));
const tiffOf = (pixels, compression, data) => tiff({ 256: W, 257: H, 258: [8, 8, 8], 259: compression, 262: 2, 273: 8, 277: 3, 278: H, 279: data.length }, data);

// All kinds of files for a picture
async function filesOf(seed, convert) {
    const photo = picture(seed), drawing = picture(seed, 7), encoded = async (pixels, options) => Buffer.from((await convert(pngOf(pixels), options)).data);
    const [lossy, flat] = [await encoded(photo, { quality: 80 }), await encoded(drawing, {})];
    return {
        "JPEG": await encoded(photo, { format: "baseline-jpeg" }), "progressive JPEG": await encoded(photo, { format: "jpeg" }),
        "WebP photo": lossy, "WebP drawing": flat, "WebP animation": animated(W, H, [lossy, await encoded(picture(seed + 9), { quality: 60 })]),
        "PNG photo": png(W, H, true), "PNG drawing": await encoded(drawing, { format: "png" }), "PNG animation": apng(W, H, [photo, drawing], [[1, 9], [1, 9]], 0),
        "GIF": gif([drawing]), "GIF animation": gif([photo, drawing, photo]),
        "TIFF": tiffOf(photo, 1, rgb(photo)), "TIFF with deflate": tiffOf(drawing, 8, deflateSync(rgb(drawing))),
    };
}

function correctChecksums(file) {
    for (let at = 8; at + 12 <= file.length;) {
        const n = file.readUInt32BE(at);
        if (at + 12 + n > file.length) return;
        file.writeUInt32BE(crc32(file.subarray(at + 4, at + 8 + n)), at + 8 + n);
        at += 12 + n;
    }
}

// Mostly changes behind the headers: other bytes, zeros, or a missing end
function damaged(file) {
    const from = random(4) ? Math.min(400, file.length >> 2) : 0, place = () => from + random(file.length - from);
    let copy = Buffer.from(file);
    for (let n = random(3); n >= 0; n--) copy[place()] = random(256);
    if (!random(3)) {
        const at = place();
        copy.fill(0, at, Math.min(copy.length, at + random(3000)));
    }
    if (!random(6)) copy = copy.subarray(0, place());
    if (file.readUInt32BE(0) === 0x89504e47) correctChecksums(copy);
    return copy;
}

test("damaged files show nothing of other pictures", async t => {
    const both = [fresh(), fresh()], own = await filesOf(1, both[0]), names = Object.keys(own);
    const others = await Promise.all([await filesOf(2, both[0]), await filesOf(3, both[1])]);
    assert(own["WebP photo"].includes("VP8 ") && own["WebP drawing"].includes("VP8L"));
    for (const name of names) {
        let shown = 0, i = 0;
        for (; shown < 40 && i < 600; i++) {
            const file = damaged(own[name]), options = settings[random(settings.length)], before = random(2) ? name : names[random(names.length)], size = settings[random(2)];
            const results = await Promise.all(both.map(async (convert, k) => {
                assert(Buffer.isBuffer(await run(convert, others[k][before], size)));
                return run(convert, file, options);
            }));
            assert.deepEqual(results[0], results[1], `${name}, file ${i} after ${before} with ${JSON.stringify(options)}`);
            shown += Buffer.isBuffer(results[0]);
        }
        t.diagnostic(`${name}: ${shown} of ${i} damaged files gave a picture`);
        assert(shown >= 8, `${name}: nearly all damaged files are refused, so this says nothing`);
    }
});

// The instance keeps up to 32 MiB. Most of that comes from the large picture, and a small one doesn't write to it.
test("damaged files show nothing of a large picture before them", async t => {
    const both = [fresh(), fresh()], own = await filesOf(1, fresh()), large = [1, 2].map(() => {
        const noise = Buffer.alloc(4 * 1000 * 1000);
        for (let i = 0; i < noise.length; i += 4) noise.writeUInt32LE(random(2 ** 31 - 1), i);
        return apng(1000, 1000, [noise], [[0, 1]], 0);
    });
    const before = async () => {
        for (const [k, convert] of both.entries()) {
            assert(Buffer.isBuffer(await run(convert, large[k], { quality: 100 })));
            assert(convert.instance.HEAPU8.length > 20 * 2 ** 20, "The picture isn't large.");
        }
    };
    for (const [name, file] of Object.entries(own)) {
        let shown = 0, i = 0;
        for (; shown < 3 && i < 200; i++) {
            const copy = damaged(file), options = settings[random(settings.length)];
            await before();
            const results = await Promise.all(both.map(convert => run(convert, copy, options)));
            for (const { loads } of both) assert.equal(loads, 1, "The instance of the large picture was dropped, so this says nothing.");
            assert.deepEqual(results[0], results[1], `${name}, file ${i} with ${JSON.stringify(options)}`);
            shown += Buffer.isBuffer(results[0]);
        }
        t.diagnostic(`${name}: ${shown} of ${i} damaged files gave a picture`);
        assert(shown, `${name}: all damaged files are refused, so this says nothing`);
    }
});
