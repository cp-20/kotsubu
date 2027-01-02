import assert from "node:assert/strict";
import { test } from "node:test";
import sharp from "sharp";
import * as given from "kotsubu";
import * as lite from "kotsubu/lite";
import { animated, apng, filtered, movie, png, stream, svg } from "./inputs.mjs";
import { gifOf } from "./screens.mjs";
import { widely } from "../native/test/wide.mjs";

// Most of these are about all that the C functions can do. Callers only see a part of it.
const full = widely(given);
const invalid = error => error instanceof given.KotsubuError && error.code === "INVALID_OPTIONS";

test("both entries validate options before taking a stream", async () => {
    for (const api of [given, lite]) {
        const body = stream(movie());
        for (const call of [api.metadata, api.convert, api.optimize]) {
            for (const options of [null, false, [], "webp", 1, { crop: true }, { width: { value: 1 } }])
                await assert.rejects(call(body, options), invalid);
            for (const key of ["width", "height", "quality"]) {
                const max = key === "quality" ? 100 : 8192;
                for (const n of [0, -1, 1.5, max + 1, NaN, Infinity, -Infinity, "1", null, false, 1n])
                    await assert.rejects(call(body, { [key]: n }), invalid);
            }
        }
        for (const call of [api.metadata, api.convert, api.optimize]) {
            for (const dpr of [0, 0.5, -1, 4.1, NaN, Infinity, "2", null, true, 2n, {}]) await assert.rejects(call(body, { dpr }), invalid);
            for (const fit of ["fill", "", null, 1, true, ["cover"]]) await assert.rejects(call(body, { width: 9, height: 9, fit }), invalid);
            for (const sides of [{}, { width: 9 }, { height: 9 }]) await assert.rejects(call(body, { ...sides, fit: "cover" }), invalid);
            for (const position of ["center", null, [0, 0], { x: 1.1 }, { y: -0.1 }, { x: NaN }, { x: "0" }, { x: null }, { x: 0, z: 0 }]) await assert.rejects(call(body, { width: 9, height: 9, fit: "cover", position }), invalid);
            await assert.rejects(call(body, { width: 9, height: 9, position: { x: 0 } }), invalid);
        }
        for (const key of ["effort", "lossless"])
            for (const value of ["", "Fast", "none", "auto", null, 0, 1, NaN, false, [], ["fast"], {}, Symbol("auto"), key === "lossless" ? "true" : true])
                for (const call of [api.convert, api.optimize]) await assert.rejects(call(body, { [key]: value }), invalid);
        // Until 0.20.0, there were more options. Whoever still has them reads what to write instead.
        for (const [options, message] of [[{ cpuMs: 50 }, /cpuMs is gone.*effort: "balanced" or "small"/], [{ cpuMs: undefined }, /cpuMs is gone/], [{ colors: "fine" }, /colors is gone.*effort/], [{ lossless: false }, /lossless can only be true.*effort/], [{ lossless: "auto" }, /lossless can only be true/], [{ effort: "high" }, /"fast", "balanced" or "small"/]])
            for (const call of [api.convert, api.optimize]) await assert.rejects(call(body, options), error => invalid(error) && message.test(error.message));
        for (const options of [{ format: "webp" }, { quality: 90 }, { effort: "balanced" }, { lossless: true }])
            await assert.rejects(api.metadata(body, options), invalid);
        for (const format of ["svg", "jpg", "PNG", "", null, 1])
            await assert.rejects(api.convert(body, { format }), invalid);
        assert(!body.locked);
        assert.deepEqual(await api.metadata(body), await api.metadata(movie()));
        await assert.rejects(api.optimize(movie(), { format: "svg" }), { code: "UNSUPPORTED_CONVERSION" });
    }
});

test("all own keys count, even on an object without a prototype", async () => {
    const file = png();
    for (const options of [{ [Symbol("crop")]: 1 }, Object.defineProperty({}, "widht", { value: 2 })])
        await assert.rejects(given.convert(file, options), invalid);
    const options = Object.create(null);
    Object.defineProperty(options, "width", { value: 12 });
    assert.equal((await given.convert(file, options)).width, 12);
});

test("valid bounds include both ends, either side on its own and very thin images", async () => {
    for (const [w, h, bounds, expected] of [
        [19, 13, { width: 8192, height: 8192 }, [19, 13]],
        [19, 13, { height: 5 }, [7, 5]],
        [13, 19, { width: 5 }, [5, 7]],
        [8192, 1, { width: 1 }, [1, 1]],
        [1, 8192, { height: 1 }, [1, 1]],
        [19, 13, { width: 15, height: 6 }, [8, 6]],
    ]) {
        const file = png(w, h);
        for (const call of [full.convert, lite.metadata]) {
            const { width, height } = await call(file, Object.freeze(bounds));
            assert.deepEqual([width, height], expected);
        }
    }
    for (const call of [full.metadata, lite.convert]) {
        const { width, height } = await call(svg, { width: 90, height: 120 });
        assert.deepEqual([width, height], [90, 60]);
    }
});

test("quality is \"auto\" without a number, changes lossy encodings and leaves PNG alone", async () => {
    const file = png(73, 47, true);
    for (const format of ["webp", "jpeg", "baseline-jpeg", "avif", "png"]) {
        const encode = async quality => (await full.convert(file, { format, quality })).data;
        assert.deepEqual(await encode(undefined), await encode("auto"), format);
        // 90 was the default until 0.11.0.
        (format === "png" ? assert.deepEqual : assert.notDeepEqual)(await encode(undefined), await encode(90), format);
        const low = await encode(1), high = await encode(100);
        if (format === "png") assert.deepEqual(low, high);
        else assert.notDeepEqual(low, high, format);
    }
});

test("without the options that choose between ways, each has its default", async () => {
    const files = [png(73, 47, true), movie(), svg], defaults = { effort: "balanced", colors: "auto", lossless: "auto", cpuMs: 10 };
    for (const file of files) for (const format of ["webp", "jpeg", "png"]) for (const quality of [80, 90, 100]) {
        if (format === "jpeg" && file === files[1]) continue;
        const run = async options => (await full.convert(file, { format, quality, ...options })).data, usual = await run();
        assert.deepEqual(await run(defaults), usual);
        for (const key in defaults) assert.deepEqual(await run({ [key]: undefined }), usual);
    }
});

test("each effort stands for a search of the C functions and a time", async () => {
    // A photo that is AVIF or WebP by the time, and a source that is repacked with more of it
    const some = Buffer.alloc(3 * 640 * 480).map((_, i) => 128 + 90 * Math.sin(i % 1920 / 90) * Math.cos(i / 1920 / 40) + i * 7919 % 13), photo = await sharp(some, { raw: { width: 640, height: 480, channels: 3 } }).jpeg({ quality: 60 }).toBuffer();
    const accept = "image/avif,image/webp", sizes = {}, right = { fast: { effort: "balanced", cpuMs: 10 }, balanced: { effort: "balanced", cpuMs: Infinity }, small: { effort: "small", cpuMs: Infinity } };
    for (const [file, options] of [[photo, { accept, width: 460, quality: 80 }], [photo, { format: "avif", width: 200 }], [png(73, 47, true), { format: "png" }], [png(73, 47, true), { lossless: true }], [movie(), { accept }], [svg, {}]]) {
        for (const effort in right) {
            const { data, format } = await given.convert(file, { ...options, effort });
            assert.deepEqual(data, (await full.convert(file, { ...options, ...right[effort] })).data, `${effort} ${JSON.stringify(options)}`);
            if (options.quality) sizes[effort] = [format, data.length];
        }
        // Without an effort, it's the first one.
        const usual = (await given.convert(file, options)).data;
        for (const effort of [undefined, "fast"]) assert.deepEqual((await given.convert(file, { ...options, effort })).data, usual);
        assert.deepEqual(usual, (await full.convert(file, options)).data);
    }
    assert.deepEqual(Object.values(sizes).map(([format]) => format), ["webp", "avif", "avif"]);
    assert(sizes.small[1] < sizes.balanced[1]);
});

/** The names of the chunks with pixels, also those in the frames of an animation */
function coded(data) {
    const file = Buffer.from(data), names = [];
    const walk = (from, to) => {
        for (let i = from; i < to; i += 8 + file.readUInt32LE(i + 4) + 1 & ~1) {
            const name = file.toString("latin1", i, i + 4);
            if (name === "ANMF") walk(i + 24, i + 8 + file.readUInt32LE(i + 4));
            else if (name.startsWith("VP8") && name !== "VP8X") names.push(name);
        }
    };
    walk(12, file.length);
    return names;
}
const pixels = data => sharp(Buffer.from(data), { pages: -1 }).ensureAlpha().raw().toBuffer();

test("lossless decides about WebP files, whatever the quality is", async () => {
    // Noise, which is smaller with losses, a drawing, which is smaller without, and an animation of noise
    const noise = png(73, 47, true), drawing = Buffer.from((await full.convert(svg, { format: "png" })).data);
    const frames = await Promise.all([noise, png(73, 47, false), noise].map(file => full.convert(file, { quality: 100 })));
    const moving = animated(73, 47, frames.map(({ data }) => Buffer.from(data)));
    for (const file of [noise, drawing, moving]) for (const quality of [40, 90, 100]) {
        const run = lossless => full.convert(file, { quality, lossless }).then(r => r.data), exact = await run(true);
        assert(coded(exact).every(name => name === "VP8L"));
        assert.deepEqual(await pixels(exact), await pixels((await full.convert(file, { quality: 100 })).data));
        assert.equal(coded(await run(false))[0], "VP8 ");
    }
});

test("only WebP has a choice about lossless files, and PNG always is one", async () => {
    const file = png(), body = stream(file);
    assert.deepEqual((await full.convert(file, { format: "png", lossless: true })).data, (await full.convert(file, { format: "png" })).data);
    for (const format of ["png", "jpeg", "baseline-jpeg", "avif", "svg"]) for (const lossless of [true, false]) {
        if (format === "png" && lossless === true) continue;
        await assert.rejects(full.optimize(body, { format, lossless }), invalid);
        if (format !== "svg") await assert.rejects(full.convert(body, { format, lossless }), invalid);
    }
    assert(!body.locked);
    // The other options are only wishes.
    for (const options of [{ effort: "fast" }, { colors: "fine" }, { lossless: "auto" }]) for (const format of ["png", "jpeg", "avif"])
        assert.equal((await full.convert(file, { format, ...options })).format, format);
});

/** For each scan of a JPEG file: does it only have one more bit for levels that earlier scans began? */
function refining(data) {
    const file = Buffer.from(data), found = [];
    for (let at = 2; file[at + 1] !== 0xd9;) {
        const marker = file[at + 1], end = at + 2 + file.readUInt16BE(at + 2);
        at = end;
        if (marker !== 0xda) continue;
        found.push(file[end - 1] >> 4 > 0);
        while (file[at] !== 255 || file[at + 1] === 0) at++;
    }
    return found;
}

test("the effort and the size decide if progressive JPEG files send the last bits of brightness apart, with the same pixels", async () => {
    // Just as many pixels as may have such scans with the usual effort, and one row more
    for (const [height, few] of [[640, true], [641, false]]) {
        const file = png(640, height, true);
        for (const quality of [40, 80, 90, 96, 97, 100]) {
            const [usual, fast, small] = await Promise.all(["balanced", "fast", "small"].map(async effort => (await full.convert(file, { format: "jpeg", quality, effort })).data));
            assert.deepEqual(usual, few ? small : fast);
            assert(refining(small).some(Boolean));
            // The finest files always do that.
            if (quality >= 97) assert.deepEqual(small, fast);
            else assert(refining(fast).length > 1 && !refining(fast).some(Boolean));
            assert.deepEqual(await pixels(small), await pixels(fast));
        }
    }
});

test("all options work together", async () => {
    const photo = (await full.convert(png(73, 47, true), { format: "jpeg" })).data;
    for (const file of [photo, png(40, 31, true), movie(), svg]) for (const format of ["webp", "jpeg", "baseline-jpeg", "png"]) {
        if (format.endsWith("jpeg") && file !== photo && file !== svg) continue;
        for (const effort of ["fast", "balanced", "small"]) for (const colors of ["auto", "simple", "fine"]) for (const lossless of format === "webp" ? ["auto", true, false] : ["auto"])
            for (const [quality, width] of [[30, 24], [89, 40], [90, 24], [100, 40]]) {
                const options = { format, quality, width, effort, colors, lossless }, result = await full.convert(file, options);
                assert(result.width <= width, JSON.stringify(options));
                assert.equal((await full.metadata(result.data)).width, result.width, JSON.stringify(options));
            }
    }
});

test("the effort for PNG files changes their size, but no pixel of a picture that keeps its size", async () => {
    // Large enough for all ways: rings of 24 colors, a gradient with shapes, and noise like that of a photo
    const w = 640, h = 400;
    const raw = (w, h, color) => sharp(Buffer.from(Array.from({ length: w * h }, (_, i) => color(i % w, Math.floor(i / w))).flat()), { raw: { width: w, height: h, channels: 3 } }).png().toBuffer();
    const shape = (x, y) => (Math.hypot(x % 317 - 158, y % 193 - 96) < 80) + 2 * (x * 3 + y * 2 >> 8 & 1);
    const ring = i => [40 + 3 * i, 250 - 4 * i, i * 37 % 200];
    const files = {
        drawing: raw(w, h, (x, y) => ring(Math.floor(Math.hypot(x - 300, y - 460) / 30) % 24)),
        gradient: raw(w, h, (x, y) => [x >> 2, y >> 1, 30 * shape(x, y)]),
        photo: raw(w, h, (x, y) => [0, 1, 2].map(c => 128 + 60 * Math.sin((x + c * y) / 37) + (Math.imul(y * w + x + c, 0x9e3779b1) >>> 28))),
    };
    for (const [name, file] of Object.entries(files)) {
        const run = async (effort, width) => Buffer.from((await full.convert(await file, { format: "png", effort, width })).data);
        for (const width of [w, 64]) {
            const [usual, fast, small] = await Promise.all(["balanced", "fast", "small"].map(effort => run(effort, width)));
            // A fast reduction has other pixels.
            for (const other of width === w ? [fast, small] : [small]) assert.deepEqual(await pixels(other), await pixels(usual), name);
            assert(small.length <= usual.length, `${name}, ${width}: ${small.length} bytes, and ${usual.length} with the usual effort`);
            // It skips rows that repeat less than a fifth of their bytes, so it can hardly lose more than that.
            assert(fast.length <= 1.3 * usual.length, `${name}, ${width}: ${fast.length} bytes, and ${usual.length} with the usual effort`);
            if (name === "drawing" && width === w) assert(small.length < usual.length && usual.length < fast.length, `${[small, usual, fast].map(f => f.length)}`);
        }
    }
});

test("effort: \"small\" never makes a PNG file larger", async () => {
    // Drawings like tables: labels in rows, paper with lines, codes and a calendar, all with a row that has each color once
    const pictures = [[400, 300, 256, "labels"], [360, 240, 64, "labels"], [360, 240, 64, "paper"], [640, 480, 16, "codes"], [400, 300, 256, "calendar"]];
    for (const [w, h, count, kind] of pictures) {
        let seed = 871, fill = 1;
        const some = n => (seed = Math.imul(1664525, seed) + 1013904223 >>> 0) * n / 2 ** 32 | 0;
        const colors = Array.from({ length: count }, () => some(1 << 24)), code = Array.from({ length: 255 }, () => some(128) | 1), data = Buffer.alloc(3 * w * h);
        const draw = {
            labels: (a, v) => { if (!a) fill = some(255); return v === 18 ? 4 : a < 4 || a >= 45 || v < 4 || v > 13 ? 0 : code[(fill + a) % 255] >> v % 7 & 1; },
            paper: (a, v, x) => !a || !v ? 2 : x % 11 === 2 && v < 5 ? 1 : some(15) ? 0 : 3,
            codes: (a, v) => { if (!a) fill = some(255); return some(25) ? code[fill] >> a % 7 & 1 : some(count); },
            calendar: (a, v, x, y) => { const k = (Math.floor(y / 43) * 17 + Math.floor(x / 71) * 131) % 255; return !a || !v ? 4 : v === 4 && a < 42 ? k % count : v > 9 && v < 20 && a >= 8 && a < 49 ? code[(k + a) % 255] >> v % 7 & 1 : 0; },
        }[kind], [cellW, cellH] = { labels: [57, 19], paper: [5, 5], codes: [5, 5], calendar: [71, 43] }[kind];
        for (let i = 0; i < w * h; i++) {
            const x = i % w, y = Math.floor(i / w), index = draw(x % cellW, y % cellH, x, y);
            data.writeUIntBE(colors[i < count ? i : index], 3 * i, 3);
        }
        const file = await sharp(data, { raw: { width: w, height: h, channels: 3 } }).png().toBuffer();
        const [usual, small] = await Promise.all(["balanced", "small"].map(async effort => (await full.convert(file, { format: "png", effort })).data));
        assert(small.length <= usual.length, `${kind}, ${w} × ${h}: ${small.length} bytes, and ${usual.length} with the usual effort`);
        assert.deepEqual(await pixels(small), await pixels(usual), kind);
    }
});

test("effort: \"small\" never makes a PNG file with many colors or frames larger", async () => {
    // Stripes and tiles. In a file with frames, the second one has a single new pixel, or all colors change their places.
    const picture = (w, h, count, tiled, step, veil) => {
        const pixels = Buffer.alloc(4 * w * h);
        for (let i = 0; i < w * h; i++) {
            const x = i % w, y = Math.floor(i / w), k = tiled ? Math.imul((x >> 1) % 35 * 41 + (y >> 2) % 35 * 97 + 5, 40503) >>> 9 : x + (y >> 3) * 13;
            pixels.writeUInt32BE((Math.imul((k + step) % count + 43, 0x9e3779b1) | (veil ? 0 : 255)) >>> 0, 4 * i);
        }
        return pixels;
    };
    for (const [w, h, count] of [[600, 480, 11], [840, 450, 13], [300, 200, 11], [100, 90, 11], [300, 200, 700]]) for (const tiled of [false, true]) {
        const first = picture(w, h, count, tiled, 0), edited = Buffer.from(first);
        edited.writeUInt32BE(0x0111b7ff, 0);
        const still = pixels => sharp(pixels, { raw: { width: w, height: h, channels: 4 } }).png().toBuffer(), delays = [[3, 100], [3, 100]];
        const files = {
            edited: apng(w, h, [first, edited], delays, 3),
            moved: apng(w, h, [first, picture(w, h, count, tiled, 1)], delays, 3),
            still: await still(first),
            veiled: await still(picture(w, h, count, tiled, 0, true)),
        };
        for (const [name, file] of Object.entries(files)) {
            const [usual, small] = await Promise.all(["balanced", "small"].map(async effort => (await full.convert(file, { format: "png", effort })).data));
            const say = `${name}, ${w} × ${h}, ${count} colors, ${tiled ? "tiles" : "stripes"}`;
            assert(small.length <= usual.length, `${say}: ${small.length} bytes, and ${usual.length} with the usual effort`);
            const [a, b] = await Promise.all([usual, small].map(async data => (await full.convert(data, { format: "webp", lossless: true })).data));
            assert((await sharp(a, { animated: true }).ensureAlpha().raw().toBuffer()).equals(await sharp(b, { animated: true }).ensureAlpha().raw().toBuffer()), say);
        }
    }
});

test("a fast reduction looks the same", async () => {
    // Waves, and edges in all directions
    const w = 311, h = 207, source = Buffer.alloc(3 * w * h);
    for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) for (let c = 0; c < 3; c++)
        source[3 * (y * w + x) + c] = 128 + 60 * Math.sin((x + c * y) / (5 + c)) + (Math.hypot(x - 150, y - 100) % 60 < 30 ? 50 : -50);
    const picture = () => sharp(source, { raw: { width: w, height: h, channels: 3 } });
    for (const file of [picture().jpeg({ quality: 95 }), picture().webp({ quality: 95 }), picture().webp({ lossless: true })].map(p => p.toBuffer())) for (const [format, quality, width] of [["webp", 95, 200], ["jpeg", 95, 200], ["webp", 100, 110], ["webp", 95, 61]]) {
        const run = async effort => pixels((await full.convert(await file, { format, quality, width, effort })).data), usual = await run("balanced"), fast = await run("fast");
        assert.equal(fast.length, usual.length);
        assert.notDeepEqual(fast, usual);
        const error = fast.reduce((sum, v, i) => sum + Math.abs(v - usual[i]), 0) / fast.length;
        assert(error < 3, `${format} ${width}: ${error} levels`);
    }
});

test("effort: \"fast\" makes AVIF files without slanted predictions", async () => {
    // Stripes with soft edges, which go up by 1 pixel for each 2 to the right. Each block goes on with those next to it.
    const side = 192, wave = (x, y) => Math.tanh(4 * Math.sin((x + 2 * y) / 14)), stripes = Buffer.from(Array.from({ length: side * side }, (_, i) => 128 + 90 * wave(i % side, Math.floor(i / side))));
    const file = await sharp(stripes, { raw: { width: side, height: side, channels: 1 } }).png().toBuffer();
    let most = 0, least = 0;
    for (const quality of [40, 60, 80]) {
        const [fast, usual, small] = await Promise.all(["fast", "balanced", "small"].map(async effort => (await full.convert(file, { format: "avif", quality, effort })).data));
        assert(usual.length < 0.8 * fast.length, `quality ${quality}: ${usual.length} bytes, and ${fast.length} with less effort`);
        most += usual.length, least += small.length;
        const [known, ...seen] = await Promise.all([file, fast, usual, small].map(pixels));
        for (const got of seen) {
            const far = got.reduce((sum, v, i) => sum + Math.abs(v - known[i]), 0) / got.length;
            assert(far < 8, `quality ${quality}: ${far} levels`);
        }
    }
    // For one quality, one of both can also have more bytes and smaller errors.
    assert(least < most, `${least} bytes with more effort, and not ${most}`);
});

test("lossy WebP files with effort: \"small\" are smaller at the same quality", async () => {
    // Rings, cells, lines and bricks. A better search for modes alone once made these files larger, because it only improved their look
    const w = 240, h = 180, ease = t => t * t * (3 - 2 * t);
    const noise = (x, y, k) => (Math.imul(Math.imul(x, 0x9e3779b1) ^ Math.imul(y, 0x85ebca6b) ^ Math.imul(k, 0xc2b2ae35), 0x27d4eb2f) >>> 0) / 2 ** 32;
    const smooth = (x, y, size, k) => {
        const i = Math.floor(x / size), j = Math.floor(y / size), a = ease(x / size - i), b = ease(y / size - j);
        return (noise(i, j, k) * (1 - a) + noise(i + 1, j, k) * a) * (1 - b) + (noise(i, j + 1, k) * (1 - a) + noise(i + 1, j + 1, k) * a) * b;
    };
    const kinds = [
        (x, y, s) => 128 + 90 * Math.sin(Math.hypot(x - 100, y - 80 * s) / 3),
        (x, y, s) => [1, 2, 3].reduce((sum, k) => sum + (smooth(x, y, 40 / k, k + 9 * s) > 0.5 ? 50 : -50) / k, 128),
        (x, y, s) => { const turn = 3 * smooth(x, y, 90, s); return 128 + 70 * Math.sin((x * Math.cos(turn) + y * Math.sin(turn)) / 2.5); },
        (x, y, s) => y % 16 < 2 || (x + (y >> 4) * 13 * s) % 32 < 2 ? 60 : 160 + 40 * smooth(x, y, 6, s),
    ];
    const bytes = { balanced: 0, small: 0 };
    for (const light of kinds) for (const seed of [1, 2, 3]) {
        const data = Buffer.alloc(3 * w * h);
        for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) for (let c = 0; c < 3; c++)
            data[3 * (y * w + x) + c] = Math.max(0, Math.min(255, light(x, y, seed) + 30 * (smooth(x, y, 60, 30 + c) - 0.5)));
        const file = await sharp(data, { raw: { width: w, height: h, channels: 3 } }).png().toBuffer();
        for (const effort in bytes) {
            const result = Buffer.from((await full.convert(file, { format: "webp", quality: 80, effort })).data);
            assert.equal(result.toString("latin1", 12, 16), "VP8 ");
            bytes[effort] += result.length;
        }
    }
    assert(bytes.small < bytes.balanced, JSON.stringify(bytes));
});

test("fine colors come from the pixels of a photo with many strong colors", async () => {
    // Two kinds of red without any order. After losses, many samples are beyond what a pixel can be. 160 columns need all samples of the file
    const w = 240, h = 160, source = Uint8Array.from({ length: 3 * w * h }, (_, i) => i % 3 ? 0 : Math.imul(i / 3 + 1, 0x9e3779b1) >>> 15 & 1 ? 255 : 120);
    for (const kind of ["jpeg", "webp"]) {
        const file = await sharp(source, { raw: { width: w, height: h, channels: 3 } })[kind]({ quality: 40 }).toBuffer(), exact = await pixels((await full.convert(file, { format: "png", width: 160 })).data);
        for (const format of ["webp", "jpeg"]) {
            const [usual, fine] = await Promise.all(["simple", "fine"].map(async colors => (await pixels((await full.convert(file, { format, quality: 90, width: 160, colors, ...(format === "webp" && { lossless: false }) })).data)).reduce((sum, v, i) => sum + Math.abs(v - exact[i]), 0) / exact.length));
            assert(fine < .7 * usual, `${kind} to ${format}: ${fine} and ${usual} levels`);
        }
    }
});

test("colors decides whether later frames of a reduced GIF file can be lossless", async () => {
    // Waves with noise in 200 colors, and next to them a gray area with red squares, one more in each frame
    const w = 480, h = 320, colors = Array.from({ length: 200 }, (_, i) => [i + 20, 255 - i, i * 7 % 200]).concat([[255, 0, 0], [90, 90, 90]]);
    const wave = Uint8Array.from({ length: w * h }, (_, i) => i % w >= 240 ? 201 : 60 + 59 * Math.sin(i % w / 9) + (Math.imul(i, 0x9e3779b1) >>> 0) % 80);
    const square = x => ({ x, y: 128, w: 12, h: 12, gone: 1, delay: 5, indices: new Uint8Array(144).fill(200) });
    const first = { x: 0, y: 0, w, h, gone: 1, delay: 5, indices: wave }, file = gifOf(w, h, colors, [first, ...[254, 286, 318, 350, 382, 414].map(square)]);
    const last = async (options, input = file) => {
        const data = Buffer.from((await full.convert(input, options)).data), found = [];
        for (let at = 12; at < data.length; at += 8 + (data.readUInt32LE(at + 4) + 1 & ~1))
            if (data.toString("latin1", at, at + 4) === "ANMF") found.push(data.toString("latin1", at + 24, at + 28) === "VP8L" ? "exact" : "lossy");
        assert.equal(found.length, 7);
        assert.equal(found[0], "lossy");
        return found.at(-1) === "exact" ? "fine" : "simple";
    };
    for (const [quality, colors, expected] of [[80, "auto", "simple"], [80, "simple", "simple"], [80, "fine", "fine"], [94, "auto", "simple"], [94, "fine", "fine"],
        [95, "auto", "fine"], [95, "simple", "simple"], [99, "simple", "simple"], [99, "fine", "fine"]])
        assert.equal(await last({ width: 240, quality, colors }), expected, `${colors} at quality ${quality}`);
    // With their own size, frames only become planes below quality 90.
    assert.equal(await last({ quality: 90 }), "fine");
    // These squares move in a large pattern, which needs far more bytes with losses. So without a wish, the frames stay as they are.
    const pattern = k => ({ x: 240, y: 0, w: 240, h, gone: 1, delay: 5, indices: Uint8Array.from({ length: 240 * h }, (_, i) => 200 + ((i % 240 >> 2) + (Math.floor(i / 240) >> 2) * (k + 1) & 3 ? 1 : 0)) });
    const many = gifOf(w, h, colors, [first, ...[0, 1, 2, 3, 4, 5].map(pattern)]);
    assert.equal(await last({ width: 240, quality: 90 }, many), "fine");
    assert.equal(await last({ width: 240, quality: 90, colors: "simple" }, many), "simple");
});

test("a reduced GIF file shows slow changes as well as if all of its frames were pixels", async () => {
    // Noise in waves, and next to it gray stripes or squares that move away from the gray in small steps. Nobody sees the first steps, so frames leave them out.
    // The frames after them can become brightness and colors at once. When these forgot what was left out before, twice as much was missing.
    const w = 160, h = 96, waves = Array.from({ length: 200 }, (_, i) => [i + 20, 255 - i, i * 7 % 200]), grays = Array.from({ length: 41 }, (_, i) => [100 + i, 100 + i, 100 + i]), all = [...waves, ...grays];
    const stripes = x => x & 2 ? 1 : -1, squares = (x, y) => x + y & 2 ? 1 : -1;
    const worst = [];
    for (const [quality, colors, turn, far] of [[91, "auto", stripes, [0, 1, 4, 7, 8, 9]], [91, "auto", stripes, [0, 2, 4, 6, 8, 10]], [90, "auto", stripes, [0, 1, 4, 7, 9, 9, 9, 9]], [94, "auto", stripes, [0, 2, 4, 5, 7, 9, 11, 12]],
        [90, "auto", squares, [0, 3, 4, 6, 8, 8, 9]], [90, "simple", stripes, [0, 1, 4, 7, 8, 9]], [95, "simple", stripes, [0, 1, 3, 4, 5, 6, 7]], [99, "simple", squares, [0, 1, 2, 3, 4, 5, 6]]]) for (const own of [false, true]) {
        // Frames of up to 10 ms never stay for others.
        const frames = far.map((v, k) => ({ x: 0, y: 0, w, h, gone: 1, delay: 1, ...own && k === 2 && { colors: all }, indices: Uint8Array.from({ length: w * h }, (_, i) => {
            const x = i % w, y = Math.floor(i / w);
            return x < 80 ? 60 + 59 * Math.sin(x / 9) + (Math.imul(i, 0x9e3779b1) >>> 0) % 80 : 220 + turn(x, y) * v;
        }) }));
        const file = gifOf(w, h, all, frames), screens = async options => sharp((await full.convert(file, { width: 80, ...options })).data, { animated: true }).removeAlpha().raw().toBuffer();
        const [right, fine, ours] = await Promise.all([{ quality: 100 }, { quality, colors: "fine" }, { quality, colors }].map(screens));
        assert.equal(ours.length, right.length);
        // How far are the pixels of each frame from the right ones at most, on the left and on the right?
        const most = screen => {
            const found = new Uint8Array(2 * far.length);
            screen.forEach((v, i) => { const n = Math.floor(i / 3), part = 2 * Math.floor(n / 3840) + (n % 80 >= 44 ? 1 : 0); found[part] = Math.max(found[part], Math.abs(v - right[i])); });
            return [...found];
        };
        const [a, b] = [ours, fine].map(most);
        // Both ways can leave out a change of up to five levels, but not at the same time.
        a.forEach((v, i) => v > Math.max(5, b[i] + 1) && worst.push(`quality ${quality}, ${colors}${own ? ", own colors" : ""}: ${v} instead of ${b[i]} levels off in frame ${i >> 1}`));
    }
    assert.deepEqual(worst, []);
});

test("small PNG files get filters where these save most of the bytes", async () => {
    // 16 colors that repeat in each row, and get brighter to the bottom and maybe to the right. After a filter, most rows are the
    // same. An estimate from some of the rows said the opposite, and then the files had two to nine times as many bytes.
    for (const [side, right, most] of [[72, 0, 450], [96, 0, 600], [128, 0, 800], [128, 3, 1100]]) {
        const file = filtered(side, side, 3, 0, (_, at, y) => {
            const x = Math.floor(at / 3), color = (x + (y >> 4)) % 16;
            return color * [37, 53, 71][at % 3] % 90 + (right * x >> 2) + (y >> 2);
        });
        const { data } = await lite.convert(file, { format: "png" });
        assert(data.length < most, `${side} pixels: ${data.length} bytes`);
    }
});

test("lines in equal distances don't decide alone about the filters of a PNG file", async () => {
    // Some rows tell about all of them. When these had equal distances, all of them could be on the lines of a picture, and then it got no filters,
    // or a filter for each row instead of one for eight. So the place of the first line mattered: up to 17 times as many bytes. Samples decide
    // about a picture in doubt. They aren't always right, but they are for these distances.
    const wrong = [], width = 160, colors = [[220, 64, 76], [19, 236, 172]];
    for (const distance of [4, 5, 8, 9, 12, 15, 16, 20, 21, 24, 28, 32, 33, 40, 48, 63]) {
        const height = 32 * distance + 1, first = 1 + Math.floor((height - 1) / 64), sizes = [];
        for (const line of [first, first + (distance >> 1)]) {
            const file = filtered(width, height, 3, 0, (_, at, y) => {
                const x = Math.floor(at / 3);
                return (y - line) % distance ? [x + 2 * y, x + y, y][at % 3] : colors[x % 2][at % 3];
            });
            sizes.push((await lite.convert(file, { format: "png" })).data.length);
        }
        if (sizes[0] > 1.1 * sizes[1]) wrong.push(`a line every ${distance} rows: ${sizes[0]} instead of ${sizes[1]} bytes`);
    }
    assert.deepEqual(wrong, []);
});

test("the worst known PNG files don't get worse", async () => {
    // The estimate and the samples are wrong about these. With one filter for eight rows, or with none, they would have as many bytes as in the fifth
    // column. Nobody wants the factors behind that: if a change makes one of them smaller, lower it here, too.
    const gradients = { panel: (x, y) => [x + 2 * y, x + y, y], plane: (x, y) => [x, y, 77], linear: (x, y) => [x + 57 * y, 3 * x + y, 4 * x + 2 * y] };
    const lines = {
        dashes: x => [24, 16, 8].map(shift => Math.imul(x % 17 + 43, 0x9e3779b1) >>> shift),
        alternating: x => x % 2 ? [19, 236, 172] : [220, 64, 76],
        black: () => [0, 0, 0],
    };
    const wrong = [];
    for (const [distance, height, line, gradient, best, most] of [
        [16, 200, "black", "panel", 1547, 44],
        [4, 129, "dashes", "plane", 1077, 44],
        [4, 129, "dashes", "linear", 1269, 41],
        [2, 258, "alternating", "panel", 3971, 25],
        [2, 258, "alternating", "linear", 4123, 24],
        [4, 129, "alternating", "linear", 1230, 22],
        [2, 258, "dashes", "linear", 5896, 18],
        [12, 385, "dashes", "panel", 3184, 17],
    ]) {
        const first = (1 + Math.floor((height - 1) / 64)) % distance, file = filtered(512, height, 3, 0, (_, at, y) => {
            const x = Math.floor(at / 3);
            return (y % distance === first ? lines[line](x) : gradients[gradient](x, y))[at % 3] & 255;
        });
        const size = (await lite.convert(file, { format: "png" })).data.length;
        if (size > most * best) wrong.push(`${line} every ${distance} rows on ${gradient}: ${size} bytes, ${(size / best).toFixed(1)} times as many as needed`);
    }
    assert.deepEqual(wrong, []);
});

test("larger PNG files aren't many times as large as with better filters", async () => {
    // The same colors on a light gradient to the right or to the bottom. An estimate alone chose no filters, and then
    // the files had three to thirteen times as many bytes.
    for (const [w, h, right, down, most] of [[400, 120, 1, 0, 1000], [300, 200, 2, 0, 1300], [240, 240, 0, 1, 1400], [90, 360, 0, 1, 1600]]) {
        const file = filtered(w, h, 3, 0, (_, at, y) => {
            const x = Math.floor(at / 3), color = (x + (y >> 4)) % 16;
            return color * [37, 53, 71][at % 3] % 90 + (right * x >> 2) + (down * y >> 2);
        });
        const { data } = await lite.convert(file, { format: "png" });
        assert(data.length < most, `${w} x ${h} pixels: ${data.length} bytes`);
    }
});

test("the effort changes how long lossless WebP files of drawings are, but no pixel", async () => {
    // Discs with smooth edges, more or less of them, in few colors or many
    for (const [w, h, discs, shades] of [[640, 480, 40, 4], [1000, 700, 12, 9], [900, 1000, 150, 15], [300, 200, 20, 40], [120, 100, 9, 8]]) {
        const source = Buffer.alloc(3 * w * h, 255);
        for (let i = 0; i < discs; i++) {
            const x0 = (i * 7919 + 100) % w, y0 = (i * 6271 + 50) % h, r = 8 + (i * 37) % 90, ink = 30 * (i % 4);
            for (let y = Math.max(0, y0 - r - 1); y < Math.min(h, y0 + r + 2); y++) for (let x = Math.max(0, x0 - r - 1); x < Math.min(w, x0 + r + 2); x++) {
                const cover = Math.round(Math.min(1, Math.max(0, r - Math.hypot(x - x0, y - y0) + 0.5)) * shades) / shades;
                if (cover) source.fill(Math.round(255 + (ink - 255) * cover), 3 * (y * w + x), 3 * (y * w + x) + 3);
            }
        }
        const file = await sharp(source, { raw: { width: w, height: h, channels: 3 } }).png().toBuffer();
        const [fast, usual, small] = await Promise.all(["fast", "balanced", "small"].map(async effort => (await full.convert(file, { format: "webp", lossless: true, effort })).data));
        for (const data of [fast, usual, small]) assert((await sharp(data).removeAlpha().raw().toBuffer()).equals(source), `${w} x ${h}`);
        const lengths = `${w} x ${h}: ${fast.length}, ${usual.length}, ${small.length} bytes`;
        assert(small.length <= usual.length + 8, lengths);
        assert(fast.length <= usual.length * 1.25, lengths);
        if (w > 500) assert(fast.length > usual.length, lengths);
    }
});

test("the effort also changes animations without losses, but no pixel of a frame", async () => {
    // Discs with smooth edges on a gradient, or on one color. One moves, and in the last frame, only one pixel is new.
    const w = 420, h = 300, colors = Array.from({ length: 160 }, (_, i) => i < 64 ? [4 * i, 90 + i, 255 - 3 * i] : [i, 255 - i, (i * 37) & 255]);
    for (const plain of [0, 1]) {
        const frame = step => {
            const indices = Uint8Array.from({ length: w * h }, (_, i) => plain ? 7 : (i % w >> 3) + (Math.floor(i / w) >> 5));
            for (let k = 0; k < 40; k++) {
                const x0 = (k * 7919 + 30 + (k % 4 ? 0 : 9 * step)) % w, y0 = (k * 6271 + 50) % h, r = 8 + k * 37 % 40;
                for (let y = Math.max(0, y0 - r); y < Math.min(h, y0 + r); y++) for (let x = Math.max(0, x0 - r); x < Math.min(w, x0 + r); x++) {
                    const cover = Math.round(Math.min(1, Math.max(0, r - Math.hypot(x - x0, y - y0))) * 4);
                    if (cover) indices[y * w + x] = 64 + 4 * (k % 24) + cover - 1;
                }
            }
            return { x: 0, y: 0, w, h, gone: 1, delay: 5, indices };
        };
        const frames = [0, 1, 2, 2].map(frame);
        frames[3].indices[5 * w + 5] ^= 1;
        const file = gifOf(w, h, colors, frames), screens = async data => sharp((await full.convert(data, { format: "webp", quality: 100 })).data, { animated: true }).ensureAlpha().raw().toBuffer();
        const source = await sharp(file, { animated: true }).ensureAlpha().raw().toBuffer();
        for (const format of ["png", "webp"]) {
            const [fast, usual, small] = await Promise.all(["fast", "balanced", "small"].map(async effort => (await full.convert(file, { format, quality: 100, effort })).data));
            const lengths = `${format} ${plain}: ${fast.length}, ${usual.length}, ${small.length} bytes`;
            for (const data of [fast, usual, small]) {
                assert.equal((await full.metadata(data)).frames, 4, lengths);
                assert((await screens(data)).equals(source), lengths);
            }
            assert(small.length < usual.length, lengths);
            // The usual way for frames of WebP files is the fastest one already.
            assert(format === "webp" ? Buffer.from(fast).equals(Buffer.from(usual)) : fast.length > usual.length && fast.length <= 1.3 * usual.length, lengths);
        }
    }
});

test("results with any options do not depend on what was converted before", async () => {
    const photo = Buffer.from((await full.convert(png(73, 47, true), { format: "jpeg" })).data);
    const files = [png(73, 47, true), photo, movie(), svg];
    const jobs = [];
    for (const file of files) for (const [format, effort, colors, lossless] of [
        ["webp", "fast", "simple", "auto"], ["webp", "small", "fine", true], ["webp", "balanced", "auto", false],
        ["jpeg", "fast", "fine", "auto"], ["png", "small", "simple", "auto"],
    ]) {
        if (format === "jpeg" && file === files[2]) continue;
        jobs.push({ file, options: { format, quality: 80, width: 40, effort, colors, lossless } });
    }
    const forward = [];
    for (const job of jobs) forward.push(Buffer.from((await full.convert(job.file, job.options)).data));
    const backward = [];
    for (let i = jobs.length - 1; i >= 0; i--) backward[i] = Buffer.from((await full.convert(jobs[i].file, jobs[i].options)).data);
    forward.forEach((bytes, i) => assert.deepEqual(backward[i], bytes, `${i}: ${JSON.stringify(jobs[i].options)}`));
});

test("regular colors stay the same in files without losses", async () => {
    // Steps of 64 or 255 colors that get neighboring places in the tables of all writers, in a scattered order. The tables have to move them.
    const ramps = [[-1, -1, 1, 3, 64], [-4, -2, 2, 4, 64], [-4, 0, 1, -2, 64], [2, 2, 1, 0, 255], [-2, -2, -1, -1, 255], [-3, -3, -2, -1, 255]];
    for (const [r, g, b, a, n] of ramps) {
        const w = 200, h = 150, at = (step, i, solid) => (step < 0 || (solid && !step) ? 255 : solid ? 1 : 0) + step * i & 255, source = Buffer.alloc(4 * w * h);
        for (let k = 0, seed = 7; k < w * h; k++) {
            seed = Math.imul(1664525, seed) + 1013904223 >>> 0;
            const i = Math.floor(seed / 2 ** 32 * n);
            source.set([at(r, i), at(g, i), at(b, i), at(a, i, true) || 1], 4 * k);
        }
        const file = await sharp(source, { raw: { width: w, height: h, channels: 4 } }).png().toBuffer();
        for (const options of [{ format: "png" }, { format: "webp", lossless: true }])
            assert((await sharp((await full.convert(file, options)).data).ensureAlpha().raw().toBuffer()).equals(source), `${[r, g, b, a]}: ${options.format}`);
    }
});
