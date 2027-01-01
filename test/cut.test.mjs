// fit: "cover" leaves out a part of a picture. For files that lose nothing, the result has to be the same, byte for byte, as if somebody had cut the
// picture before, and had then made that file smaller.
import assert from "node:assert/strict";
import test from "node:test";
import sharp from "sharp";
import { convert, metadata, optimize } from "kotsubu";
import { heic, hevc, png, svg } from "./inputs.mjs";
import { cut, partOf, side, upright } from "./part.mjs";
import { bmpFile, gifFile, many, movie, ownChance, pngFile, webpFile } from "../native/test/readers/sources.mjs";
import { colors, depth, fromStream, grid, heif, rotated, size } from "../native/test/readers/writers/heif.mjs";

function draw({ some, one }, w, h, few) {
    const kind = some(4), clear = !some(3), size = 3 + some(60), table = many(few ? 200 : 9, () => [some(256), some(256), some(256)]), pixels = Buffer.alloc(4 * w * h);
    for (let y = 0, at = 0; y < h; y++) for (let x = 0; x < w; x++, at += 4) {
        const n = some(1 << 30), i = kind === 0 ? n % table.length : kind === 1 ? (Math.floor(x / size) + Math.floor(y / size)) % table.length : kind === 2 ? Math.floor((x + 2 * y) / 9) % table.length : (x % 11 < 2 || y % 17 < 3) ? 1 : 0;
        const color = few || kind !== 2 ? table[i] : [x + (n & 7), y + (n >> 3 & 7), (x + y >> 1) + (n >> 6 & 7)];
        pixels.set(color.map(v => v & 255), at);
        pixels[at + 3] = clear && (kind === 1 ? i & 1 : n % 5 === 0) ? (few ? 0 : n >> 9 & 255) : 255;
    }
    return pixels;
}

const raw = (pixels, w, h) => sharp(pixels, { raw: { width: w, height: h, channels: 4 } });
const files = {
    png: async (pixels, w, h, orientation) => pngFile({ w, h, orientation, frames: [{ x: 0, y: 0, w, h, pixels }] }),
    "interlaced png": (pixels, w, h) => raw(pixels, w, h).png({ progressive: true }).toBuffer(),
    gif: async (pixels, w, h) => gifFile({ w, h, plays: 1, frames: [{ x: 0, y: 0, w, h, pixels, delay: 0, unit: 100, gone: 0 }] }),
    bmp: async (pixels, w, h) => bmpFile({ w, h, frames: [{ pixels }] }),
    webp: (pixels, w, h, orientation) => raw(pixels, w, h).webp({ lossless: true, effort: 0 }).withMetadata({ orientation }).toBuffer(),
};
const turns = new Set(["png", "webp"]);

const SEED = Number(process.env.SEED ?? 1), ROUNDS = Number(process.env.ROUNDS ?? 60);
for (const kind in files) test(`a part of a picture is the same as a file with only this part: ${kind}`, async () => {
    for (let i = 0; i < ROUNDS; i++) {
        const random = ownChance(SEED, `cut ${kind} ${i}`), { some, one } = random, large = some(3) ? 300 : 1100;
        const w = 1 + some(large), h = 1 + some(large), o = turns.has(kind) ? 1 + some(8) : 1, pixels = draw(random, w, h, kind === "gif");
        const [W, H] = upright(o, w, h), dpr = one([1, 1, 1.5, 2, 3]), width = Math.ceil((1 + some(W + 20)) / dpr), height = Math.ceil((1 + some(H + 20)) / dpr);
        const position = one([undefined, { x: 0, y: 1 }, { x: some(1001) / 1000 }, { y: some(1001) / 1000 }, { x: some(1001) / 1000, y: some(1001) / 1000 }]), { x = .5, y = .5 } = position ?? {};
        const across = Math.round(width * dpr), down = Math.round(height * dpr), p = partOf(w, h, across, down, Math.round(65536 * x) / 65536, Math.round(65536 * y) / 65536, o);
        // The smaller file may not lose anything again.
        if (side(p.a, p.b, across, down) !== p.a || side(p.b, p.a, down, across) !== p.b) continue;
        // The time depends on the length of the file, so there has to be enough of it.
        const options = { width, height, dpr, fit: "cover", cpuMs: Infinity, ...one([{ format: "png" }, { format: "webp" }, { format: "webp", quality: 80 }, { format: "webp", lossless: true }, { format: "jpeg" }]) };
        const about = `round ${i}: ${w} × ${h}, orientation ${o}, ${JSON.stringify({ ...options, position })}, part ${JSON.stringify(p)}`;
        const whole = await files[kind](pixels, w, h, o), only = await files[kind](cut(pixels, w, p), p.w, p.h, o);
        const got = await convert(whole, { ...options, ...position && { position } }), right = await convert(only, options);
        assert.equal(`${got.width} × ${got.height}`, `${Math.min(p.a, across)} × ${Math.min(p.b, down)}`, about);
        assert.equal(`${right.width} × ${right.height}`, `${got.width} × ${got.height}`, about);
        assert(Buffer.from(got.data).equals(Buffer.from(right.data)), about);
        const said = await metadata(whole, { width, height, dpr, fit: "cover", ...position && { position } });
        assert.equal([said.width, said.height, said.originalWidth, said.originalHeight].join(), [got.width, got.height, W, H].join(), about);
    }
});

// What an animation shows with each of its frames
function screensOf({ w, h, frames }, always) {
    let canvas = Buffer.alloc(4 * w * h);
    return frames.map(f => {
        const before = Buffer.from(canvas);
        for (let y = 0; y < f.h; y++) for (let x = 0; x < f.w; x++) {
            const from = 4 * (y * f.w + x), to = 4 * ((f.y + y) * w + f.x + x);
            if (f.pixels[from + 3] || !(always || f.blend)) f.pixels[from + 3] ? f.pixels.copy(canvas, to, from, from + 4) : canvas.fill(0, to, to + 4);
        }
        const shown = Buffer.from(canvas);
        if (f.gone === 1) for (let y = 0; y < f.h; y++) canvas.fill(0, 4 * ((f.y + y) * w + f.x), 4 * ((f.y + y) * w + f.x + f.w));
        if (f.gone === 2) canvas = before;
        return shown;
    });
}

async function frames(data) {
    const { data: all, info } = await sharp(data, { animated: true }).ensureAlpha().raw().toBuffer({ resolveWithObject: true }), size = 4 * info.width * (info.pageHeight ?? info.height);
    for (let i = 0; i < all.length; i += 4) if (!all[i + 3]) all.fill(0, i, i + 4);
    return { width: info.width, height: info.pageHeight ?? info.height, all: many(all.length / size, i => all.subarray(size * i, size * (i + 1))) };
}

const moving = {
    gif: async m => gifFile(m),
    png: async m => pngFile(m),
    webp: async m => webpFile({ ...m, frames: await Promise.all(m.frames.map(async f => ({ ...f, file: await raw(f.pixels, f.w, f.h).webp({ lossless: true, exact: true, effort: 0 }).toBuffer() }))) }),
};
for (const kind in moving) test(`a part of an animation is the same as a file with only this part: ${kind}`, async () => {
    for (let i = 0; i < ROUNDS / 2; i++) {
        const random = ownChance(SEED, `cut moving ${kind} ${i}`), { some, one } = random, w = 2 + some(120), h = 2 + some(120), count = 2 + some(5);
        const made = { ...movie(random, count, { side: [w, h], simple: true, even: true }), profile: undefined, orientation: 1, plays: 1 };
        for (const f of made.frames) { f.delay = 5 + some(20); f.unit = 100; if (kind === "webp") f.gone &= 1; }
        made.frames[0].gone = 0;
        const x = one([0, .5, 1, some(1001) / 1000]), y = one([0, .5, 1, some(1001) / 1000]), width = 1 + some(w + 9), height = 1 + some(h + 9), p = partOf(w, h, width, height, Math.round(65536 * x) / 65536, Math.round(65536 * y) / 65536, 1);
        if (side(p.a, p.b, width, height) !== p.a || side(p.b, p.a, height, width) !== p.b) continue;
        const about = `round ${i}: ${count} frames of ${w} × ${h} to ${width} × ${height} at ${x}, ${y}: ${JSON.stringify(p)}`, options = { width, height, fit: "cover", format: "webp", lossless: true, cpuMs: Infinity };
        const only = pngFile({ w: p.w, h: p.h, plays: 1, frames: screensOf(made, kind === "gif").map((pixels, k) => ({ x: 0, y: 0, w: p.w, h: p.h, pixels: cut(pixels, w, p), delay: made.frames[k].delay, unit: 100, gone: 0, blend: 0 })) });
        const source = await moving[kind](made), got = await convert(source, { ...options, position: { x, y } }), right = await convert(only, options);
        assert.equal(`${got.width} × ${got.height}`, `${Math.min(p.a, width)} × ${Math.min(p.b, height)}`, about);
        const found = await frames(got.data), known = await frames(right.data);
        assert.equal(found.all.length, known.all.length, about);
        found.all.forEach((screen, k) => assert(screen.equals(known.all[k]), `${about}, frame ${k}`));
        const said = await metadata(source, { width, height, fit: "cover", position: { x, y } });
        assert.equal([said.width, said.height, said.frames].join(), [got.width, got.height, count].join(), about);
    }
});

// Files with losses begin where their samples do, which can be half a pixel of the result away.
const close = {
    jpeg: (s, { one }) => s.jpeg({ quality: 95, chromaSubsampling: one(["4:2:0", "4:4:4"]), progressive: one([true, false]) }),
    tiff: (s, { one }) => s.tiff(one([{ compression: "lzw" }, { compression: "deflate", tile: true, tileWidth: 128, tileHeight: 128 }, { compression: "none" }, { compression: "jpeg", quality: 95 }])),
    avif: (s, { one }) => s.avif({ quality: 90, effort: 0, chromaSubsampling: one(["4:2:0", "4:4:4"]) }),
    "lossy webp": s => s.webp({ quality: 95, effort: 0 }),
};
for (const kind in close) test(`a part of a picture looks like a file with only this part: ${kind}`, async () => {
    const most = {};
    for (let i = 0; i < ROUNDS / 3; i++) {
        const random = ownChance(SEED, `cut close ${kind} ${i}`), { some, one } = random, w = 40 + some(one([300, 1500])), h = 40 + some(one([300, 1500])), pixels = Buffer.alloc(3 * w * h);
        const [a, b, c] = [some(9) - 4, some(9) - 4, 20 + some(200)];
        for (let y = 0, at = 0; y < h; y++) for (let x = 0; x < w; x++, at += 3) { const v = 128 + 60 * Math.sin((a * x + b * y) / 150) + 50 * Math.sin(Math.hypot(x - w / 3, y - h / 2) / 12); pixels[at] = v; pixels[at + 1] = v * .8 + 20; pixels[at + 2] = 255 - v * .7; if ((x - c) ** 2 + (y - c) ** 2 < 300) pixels.fill(20, at, at + 2); }
        const file = await close[kind](sharp(pixels, { raw: { width: w, height: h, channels: 3 } }), random).withMetadata({ orientation: 1 + some(8) }).toBuffer(), { originalWidth: W, originalHeight: H } = await metadata(file);
        const width = 8 + some(W), height = 8 + some(H), x = some(1001) / 1000, y = some(1001) / 1000, p = partOf(W, H, width, height, x, y, 1), about = `round ${i}: ${W} × ${H} to ${width} × ${height} at ${x}, ${y}: ${JSON.stringify(p)}`;
        if (side(p.a, p.b, width, height) !== p.a || side(p.b, p.a, height, width) !== p.b) continue;
        for (const format of ["png", "webp"]) {
            const got = await convert(file, { width, height, fit: "cover", position: { x, y }, format, quality: 95 });
            const whole = await sharp((await convert(file, { format: "png" })).data).ensureAlpha().raw().toBuffer();
            const right = await convert(pngFile({ w: p.w, h: p.h, frames: [{ x: 0, y: 0, w: p.w, h: p.h, pixels: cut(whole, W, p) }] }), { width, height, fit: "cover", format: "png" });
            assert.equal(`${got.width} × ${got.height}`, `${right.width} × ${right.height}`, about);
            const [found, known] = (await Promise.all([got, right].map(r => frames(r.data)))).map(f => f.all[0]), far = found.reduce((sum, v, k) => sum + Math.abs(v - known[k]), 0) / found.length;
            most[format] = Math.max(most[format] ?? 0, far);
            // A WebP file with losses has one color for 2 × 2 pixels.
            assert(far < (format === "webp" || (kind === "jpeg" && p.w > 2 * width) ? 10 : 5), `${about}, ${format}: ${far}`);
        }
    }
    console.log(kind, most);
});

test("a part of a drawing is a part of its pixels", async () => {
    const shapes = '<rect width="50%" height="70%" fill="#269"/><circle cx="90" cy="50" r="33" fill="#e52" opacity=".7"/><path d="M0 99L199 3v9L9 99z" fill="green"/><text x="30" y="60" font-size="30">ab</text>';
    for (const [w, h, scale] of [[200, 100, 1], [200, 100, 2], [100, 200, 1], [200, 100, 0.5]]) for (const space of [`width="${w}" height="${h}"`, `viewBox="0 0 ${w} ${h}"`]) {
        // Only those without a size grow.
        if (scale > 1 && !space.startsWith("view")) continue;
        const file = Buffer.from(`<svg xmlns="http://www.w3.org/2000/svg" ${space}>${shapes}</svg>`), W = w * scale, H = h * scale;
        const whole = await frames((await convert(file, { width: W, height: H, format: "png" })).data);
        for (const [x, y] of [[0, 0], [0.5, 0.5], [1, 1]]) {
            const side = Math.min(W, H), got = await frames((await convert(file, { width: side, height: side, fit: "cover", position: { x, y }, format: "png" })).data);
            assert.deepEqual([whole.width, whole.height, got.width, got.height], [W, H, side, side]);
            assert(got.all[0].equals(cut(whole.all[0], W, { x: (W - side) * x, y: (H - side) * y, w: side, h: side })), `${space} to ${side} at ${x}, ${y}`);
        }
    }
});

test("optimize() returns no other file of the source if it cuts something", async () => {
    // So small that no new file could be smaller
    const small = png(40, 20), options = { width: 20, height: 20, fit: "cover" };
    for (const file of [small, svg, await sharp(small).jpeg().toBuffer()]) {
        const { width, height, action } = await optimize(file, options);
        assert.deepEqual([action, width, height], ["encoded", 20, 20]);
    }
    assert.equal((await optimize(small, { width: 20, height: 10, fit: "cover" })).action, (await optimize(small, { width: 20, height: 10 })).action);
    await assert.rejects(optimize(svg, { width: 20, height: 7, fit: "cover", format: "svg" }), { code: "INVALID_OPTIONS" });
});

test("a part of AVIF and HEIC files", async () => {
    for (const [name, file] of [["AVIF", await sharp(png(90, 61)).avif({ effort: 0 }).toBuffer()], ["HEIC", heic]]) {
        const { originalWidth: w, originalHeight: h } = await metadata(file), side = Math.min(w, h);
        const whole = await frames((await convert(file, { format: "png" })).data);
        for (const [x, y] of [[0, 1], [1, 0], [0.5, 0.5]]) {
            const got = await frames((await convert(file, { width: side, height: side, fit: "cover", position: { x, y }, format: "png" })).data);
            assert(got.all[0].equals(cut(whole.all[0], w, { x: Math.floor((w - side) * x + 0.5), y: Math.floor((h - side) * y + 0.5), w: side, h: side })), `${name} at ${x}, ${y}`);
        }
    }
});

const furthest = (a, b) => a.reduce((most, v, i) => Math.max(most, Math.abs(v - b[i])), a.length === b.length ? 0 : 256);

// The module for AVIF gives the whole frames.
test("a part of an AVIF animation", async () => {
    const random = ownChance(SEED, "cut moving avif"), [w, h] = [96, 54], made = many(4, () => draw(random, w, h).map((v, i) => i % 4 === 3 ? 255 : v));
    const source = (await convert(pngFile({ w, h, plays: 1, frames: made.map(pixels => ({ x: 0, y: 0, w, h, pixels, delay: 5, unit: 100, gone: 0, blend: 0 })) }), { format: "avif", cpuMs: Infinity })).data;
    const lossless = { format: "webp", lossless: true, cpuMs: Infinity }, whole = await frames((await convert(source, lossless)).data);
    assert.equal(whole.all.length, 4);
    for (const [x, y] of [[0, 0], [1, 1], [0.25, 0.5]]) for (const [a, b] of [[54, 54], [96, 30]]) {
        const options = { width: a, height: b, fit: "cover", position: { x, y } }, part = { x: Math.floor((w - a) * x + 0.5), y: Math.floor((h - b) * y + 0.5), w: a, h: b };
        const got = await frames((await convert(source, { ...options, ...lossless })).data);
        assert.equal(got.all.length, 4);
        got.all.forEach((screen, k) => assert(screen.equals(cut(whole.all[k], w, part)), `frame ${k} at ${x}, ${y}`));
        // The same with a smaller result. Frames of this module go through another filter, which rounds in its own way.
        const small = await frames((await convert(source, { ...options, width: a / 2, height: b / 2, ...lossless })).data);
        const only = pngFile({ w: a, h: b, plays: 1, frames: whole.all.map(screen => ({ x: 0, y: 0, w: a, h: b, pixels: cut(screen, w, part), delay: 5, unit: 100, gone: 0, blend: 0 })) });
        const right = await frames((await convert(only, { width: a / 2, height: b / 2, ...lossless })).data);
        small.all.forEach((screen, k) => assert(furthest(screen, right.all[k]) <= 1, `${furthest(screen, right.all[k])}, smaller frame ${k} at ${x}, ${y}`));
        for (const format of ["avif", "webp"]) {
            const { width, height, frames: count } = await convert(source, { ...options, format, cpuMs: Infinity });
            assert.deepEqual([width, height, count], [a, b, 4], format);
        }
    }
});

// Longer sides than the resizer takes, so that the average of some pixels has to come first, wherever the part begins. Its cells are red.
test("a part of a HEIC photo with more than 100 megapixels", async () => {
    const { data, decoder } = fromStream(hevc, 1, 8), shared = [depth(3, 8), colors(1, 13, 6, false)], cell = { type: "hvc1", data, properties: [size(64, 40), ...shared, decoder], hidden: true };
    const [columns, rows] = [200, 205], [w, h] = [64 * columns, 40 * rows];
    for (const turn of [0, 1]) {
        const file = heif([{ type: "grid", data: grid(rows, columns, w, h), properties: [size(w, h), ...shared, ...turn ? [rotated(1)] : []], uses: { dimg: many(rows * columns, () => 2) } }, cell], "heic"), [W, H] = turn ? [h, w] : [w, h];
        assert.deepEqual((({ originalWidth, originalHeight }) => [originalWidth, originalHeight])(await metadata(file)), [W, H]);
        for (const [width, height, x, y] of [[300, 100, 0.5, 0.333], [1203, 401, 0.1, 0.77], [101, 300, 0.777, 0], [64, 64, 1, 1]]) {
            const got = await convert(file, { width, height, fit: "cover", position: { x, y }, format: "png" }), { channels } = await sharp(got.data).stats();
            assert.deepEqual([got.width, got.height], [width, height]);
            assert(channels[0].min > 240 && channels[1].max < 12 && channels[2].max < 12, `${width} × ${height}: ${JSON.stringify(channels.map(({ min, max }) => [min, max]))}`);
        }
    }
});
