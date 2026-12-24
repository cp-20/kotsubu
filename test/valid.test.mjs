// Valid files with unusual properties are converted, and others are refused
// for the right reason.
import assert from "node:assert/strict";
import { test } from "node:test";
import { convert, metadata, optimize, KotsubuError } from "kotsubu";
import * as lite from "kotsubu/lite";
import { apng, chunk, flat, movie, png, tiff } from "./inputs.mjs";

const code = expected => error => error instanceof KotsubuError && error.code === expected;
const info = async data => {
    const { width, height, frames } = await metadata(data);
    return [width, height, frames];
};

// 60 × 40 pixels like those of png(), as RGBA
const pixels = Buffer.from(Array.from({ length: 2400 }, (_, i) => {
    const x = i % 60, y = i / 60 | 0;
    return [x * 7 & 255, y * 13 & 255, x ^ y, x === 0 ? 0 : 255];
}).flat());
const channel = i => Buffer.from(pixels.filter((_, k) => k % 4 === i));
const colors = Buffer.from(pixels.filter((_, k) => k % 4 < 3));
const pairs = data => Buffer.from([...data].flatMap(x => [x, x]));

/* ---- Animations ---- */

const loops = (file, n) => Buffer.from(file).fill(Buffer.from([n & 255, n >> 8]), file.indexOf(3, 19 + 14) + 2, file.indexOf(3, 19 + 14) + 4);
const three = (delays, plays) => apng(60, 40, [pixels, pixels.map(x => x ^ 64), pixels], delays, plays);
// The file, how often it plays, and how long each frame stays, in ms
const movies = {
    "a GIF file with the highest number of repetitions": [loops(movie(), 65535), 65536, [40, 90, 50]],
    "a PNG file with the highest number of repetitions": [three([[1, 10], [1, 10], [1, 10]], 2 ** 31 - 1), 2 ** 31 - 1, [100, 100, 100]],
    "a PNG file with delays between two numbers": [three([[1, 3], [1, 3], [1, 3]], 2), 2, [333, 334, 333]],
    "a PNG file with frames that have no delay, or a delay with a zero": [three([[0, 0], [1, 0], [0, 100]], 0), 0, [0, 10, 0]],
    "a PNG file with a very long and a very short delay": [three([[65535, 1], [65535, 65535], [1, 65535]], 1), 1, [0xffffff, 1000, 0]],
    "a WebP file without delays": [flat.animated(60, 40, 3, 0), 0, [0, 0, 0]],
    "a WebP file with the longest delays": [flat.animated(60, 40, 3, 0xffffff), 0, [0xffffff, 0xffffff, 0xffffff]],
};

// The same numbers in a WebP or PNG file
function timing(data) {
    const view = new DataView(data.buffer, data.byteOffset, data.length), delays = [], webp = data[0] === 82;
    let plays;
    for (let at = webp ? 12 : 8, size; at < data.length; at += webp ? size + (size & 1) + 8 : size + 12) {
        size = view.getUint32(at + 4 * webp, webp);
        const name = String.fromCharCode(...data.subarray(at + 4 * !webp, at + 4 * !webp + 4)), start = at + 8;
        if (name === "ANIM") plays = view.getUint16(start + 4, true);
        if (name === "ANMF") delays.push(view.getUint32(start + 12, true) & 0xffffff);
        if (name === "acTL") plays = view.getUint32(start + 4);
        if (name === "fcTL") delays.push(view.getUint16(start + 20) * 1000 / view.getUint16(start + 22));
    }
    return [plays, delays];
}

for (const [name, [file, plays, delays]] of Object.entries(movies)) test(`convert ${name}`, async () => {
    const [width, height, frames] = await info(file);
    assert.equal(frames, 3);
    // AVIF shows each frame for at least a millisecond.
    const kinds = { webp: [{ format: "webp" }, 65535, 0], lossless: [{ quality: 100 }, 65535, 0], png: [{ format: "png" }, 2 ** 31 - 1, 0],
        avif: [{ format: "avif" }, 2 ** 31 - 1, 1] };
    for (const [kind, [options, most, least]] of Object.entries(kinds)) {
        let { data } = await convert(file, options);
        assert.deepEqual(await info(data), [width, height, 3], kind);
        if (kind === "avif") ({ data } = await convert(data, { format: "png" }));
        const [times, shown] = timing(data);
        assert.equal(times, Math.min(plays, most), kind);
        // PNG has only 16 bits for a delay.
        delays.forEach((ms, i) => assert(Math.abs(shown[i] - Math.max(ms, least)) <= (ms > 65535 && kind !== "webp" ? ms / 1000 : 0),
            `${kind}: ${shown} instead of ${delays}`));
    }
});

/* ---- Stills ---- */

// A color profile without tags. Some writers forget that its size should be a
// multiple of four.
function profile(size) {
    const data = Buffer.alloc(size);
    data.writeUInt32BE(size);
    data.set([4, 32], 8);
    data.write("mntrRGB XYZ ", 12);
    data.write("acsp", 36);
    data.set([0, 0, 246, 214, 0, 1, 0, 0, 0, 0, 211, 45], 68);
    return data;
}
function jpegWith(...parts) {
    const file = flat.jpeg(60, 40);
    return Buffer.concat([file.subarray(0, 2), ...parts.map(([index, count, data]) => Buffer.concat([
        Buffer.from([255, 0xe2, data.length + 16 >> 8, data.length + 16 & 255]), Buffer.from("ICC_PROFILE\0"),
        Buffer.from([index, count]), data])), file.subarray(2)]);
}
const icc = profile(132), odd = profile(133);
const stills = {
    "an animated WebP file with a single frame": flat.animated(60, 40, 1),
    ...Object.fromEntries([1, 7, 8, 9, 100].map(n => [`a WebP file with ${n} bytes behind it`, Buffer.concat([flat.webp(60, 40), Buffer.alloc(n, 65)])])),
    "a PNG file with 300 bytes behind it": Buffer.concat([png(), Buffer.alloc(300, 65)]),
    "a JPEG file with a color profile": jpegWith([1, 1, icc]),
    "a JPEG file whose color profile has an odd size": jpegWith([1, 1, odd]),
    "a JPEG file with a part of its color profile": jpegWith([1, 3, icc.subarray(0, 90)], [3, 3, icc.subarray(90)]),
    "a JPEG file with the same color profile twice": jpegWith([1, 1, icc], [1, 1, icc]),
    "a JPEG file whose color profile is not numbered": jpegWith([0, 0, icc]),
};
for (const [name, file] of Object.entries(stills)) test(`convert ${name}`, async () => {
    assert.deepEqual(await info(file), [60, 40, 1]);
    for (const format of ["webp", "png", "jpeg", "baseline-jpeg", "avif"]) for (const quality of [80, 100])
        assert.deepEqual(await info((await convert(file, { format, quality })).data), [60, 40, 1], format + quality);
});

test("a PNG file can have surplus data in its picture", async () => {
    const file = png(), end = file.length - 12;
    const more = Buffer.concat([file.subarray(0, end), chunk("IDAT", Buffer.alloc(300)), file.subarray(end)]);
    assert.deepEqual((await convert(more, { width: 30 })).data, (await convert(file, { width: 30 })).data);
});

/* ---- TIFF ---- */

const size = { 256: 60, 257: 40, 258: 8, 259: 1, 262: 2 };
const strip = (data, more) => tiff({ ...size, 273: 8, 277: 3, 278: 40, 279: data.length, ...more }, data);
// The picture in the corner of a single tile, whose size is not a multiple of 1024
const tile = Buffer.alloc(3 * 64 * 48);
for (let y = 0; y < 40; y++) colors.copy(tile, 3 * 64 * y, 3 * 60 * y, 3 * 60 * (y + 1));
const planes = [0, 1, 2].map(i => pairs(channel(i)));
const files = {
    "a strip": strip(colors),
    "a tile": tiff({ ...size, 277: 3, 322: 64, 323: 48, 324: 8, 325: tile.length }, tile),
    "16 bits": strip(pairs(colors), { 258: 16 }),
    "a plane with 16 bits for each color": strip(Buffer.concat(planes), { 258: 16, 284: 2,
        273: [0, 1, 2].map(i => 8 + 4800 * i), 279: Array(3).fill(4800) }),
    "a fourth number that is not transparency": strip(pixels, { 277: 4, 338: 0 }),
};
const opaque = pixels.map((x, i) => i % 4 === 3 ? 255 : x);
for (const [name, file] of Object.entries(files)) test(`read a TIFF file with ${name}`, async () => {
    // The first column of png() is transparent, but not that of these files.
    const expected = await convert(tiff({ ...size, 273: 8, 277: 4, 278: 40, 279: 9600, 338: 2 }, opaque), { format: "png" });
    assert.deepEqual((await lite.convert(file, { format: "png" })).data, expected.data);
});

/* ---- SVG ---- */

const drawing = (more = "", name = "svg", space = "http://www.w3.org/2000/svg", color = "#00f") =>
    `<${name}${more} xmlns${name.slice(0, -3) && ":" + name.slice(0, -4)}="${space}" viewBox="0 0 30 20">` +
    `<${name.slice(0, -3)}path fill="${color}" d="M3 3 L20 10 L5 18 Z"/></${name}>`;

test("SVG files can begin in many ways", async () => {
    const render = text => convert(new TextEncoder().encode(text), { width: 200 });
    const expected = await render(drawing());
    const type = '<!DOCTYPE svg PUBLIC "-//W3C//DTD SVG 1.1//EN" "http://www.w3.org/Graphics/SVG/1.1/DTD/svg11.dtd"';
    for (const text of [
        `\ufeff<?xml version="1.0" encoding="UTF-8"?>\n<!-- a > b --><!---->\n${type}>\n${drawing()}`,
        `${type} [\n\t<!-- ]> " -->\n\t<!ENTITY space "http://www.w3.org/2000/svg">\n\t<!ENTITY blue '#00f'> ] >${drawing("", "svg", "&space;", "&blue;")}`,
        `<?xml-stylesheet href="none.css"?>${drawing("\n")}`, drawing("", "s:svg"),
    ]) assert.deepEqual(await render(text), expected, text);
});

test("other text with an SVG element is not an SVG file", async () => {
    for (const text of [`<html>${drawing()}</html>`, `<!DOCTYPE html>${drawing()}`, `<!-- ${drawing()} -->`, `<?php ${drawing()} ?>`,
        `<!DOCTYPE svg [ ${drawing()}`, `text ${drawing()}`, "<svgs/>", "<!DOCTYPE svg>"])
        await assert.rejects(convert(new TextEncoder().encode(text)), code("UNSUPPORTED_FORMAT"), text);
});

/* ---- Refused files ---- */

test("unsupported files are not called damaged or too large", async () => {
    const data = Buffer.alloc(8 * 2400);
    for (const more of [
        { 258: 12, 262: 1, 277: 1 }, { 258: 32, 262: 1, 277: 1 }, { 258: 16, 262: 1, 277: 1, 339: 2 }, { 258: 16, 262: 1, 277: 1, 339: 3 },
        { 258: 16, 262: 5, 277: 4 }, { 259: 50000 }, { 259: 34925 }, { 259: 34887 },
    ]) await assert.rejects(convert(strip(data, more)), code("UNSUPPORTED_FORMAT"), JSON.stringify(more));
});

test("damaged files are not called unsupported or too large", async () => {
    for (const name of ["png", "interlaced", "jpeg", "progressive", "rare", "gif", "tiff", "tiffJpeg", "tiffWebp", "webp"]) {
        const file = flat[name](300, 200), part = file.subarray(0, name.startsWith("tiff") ? file.length - 100 : file.length / 3 | 0);
        // Most decoders fill the missing part of a JPEG or GIF file.
        await convert(part).then(result => assert(["jpeg", "progressive", "rare", "gif"].includes(name)), code("DECODE_FAILED"));
    }
});

// The last size that is accepted for each kind, and the first that is not
for (const [name, w, h, frames] of [
    ["jpeg", 8192, 6400], ["progressive", 8192, 6400], ["png", 4096, 4096], ["interlaced", 4000, 3000],
    ["webp", 4000, 3000], ["gif", 4000, 3000], ["tiff", 2048, 2048], ["animated", 3000, 2000, 2], ["movie", 4000, 3000, 2],
]) test(`the largest ${name} file with ${w} pixels in a row`, async () => {
    const most = flat[name](w, h, frames), more = flat[name](w, h + 1, frames), bounds = { width: 100 };
    assert.deepEqual(await info(most), [w, h, frames ?? 1]);
    assert.equal((await convert(most, bounds)).width, 100);
    for (const work of [convert, metadata]) await assert.rejects(work(more, bounds), code("LIMIT_EXCEEDED"));
    // It is too large to convert, so keep it.
    assert.equal((await optimize(more, bounds)).action, "original");
});

test("large files of rare kinds convert if there is enough memory", async () => {
    for (const [name, w, h, frames, options, width] of [
        ["rare", 4000, 3000, 1, { width: 2000 }, 2000], ["scans", 2000, 1000, 1, {}, 2000], ["scans", 2000, 1000, 1, { width: 500 }, 500],
        ["movie", 3000, 2800, 5, { width: 1024, quality: 100 }, 1024], ["movie", 2100, 2000, 2, { width: 2000, format: "png" }, 2000],
        ["animated", 3000, 2000, 5, { width: 1000 }, 1000],
    ]) {
        const result = await convert(flat[name](w, h, frames), options);
        assert.deepEqual([result.width, result.height, result.frames], [width, Math.floor(h * width / w), frames], name);
    }
    const large = flat.rare(8192, 6400);
    await assert.rejects(convert(large, { width: 100 }), code("LIMIT_EXCEEDED"));
    assert.equal((await optimize(large, { width: 100 })).action, "original");
});

test("a PNG file with more than 12 million pixels needs a small result", async () => {
    const file = flat.png(4000, 3001);
    assert.deepEqual(await info(file), [4000, 3001, 1]);
    assert.equal((await convert(file, { width: 1024 })).width, 1024);
    await assert.rejects(convert(file, { width: 1025 }), code("LIMIT_EXCEEDED"));
    assert.equal((await convert(flat.png(4000, 3000), { width: 1025 })).width, 1025);
});

test("the largest results", async () => {
    const source = flat.jpeg(8000, 6000);
    for (const [options, w, h] of [
        [{}, 2828, 2121], [{ quality: 100 }, 1788, 1341], [{ format: "png" }, 2828, 2121], [{ format: "jpeg", quality: 100 }, 2828, 2121],
        [{ format: "avif" }, 1216, 912],
    ]) {
        const result = await convert(source, { ...options, width: w });
        assert.deepEqual([result.width, result.height], [w, h]);
        await assert.rejects(convert(source, { ...options, width: w + 64 }), code("LIMIT_EXCEEDED"));
        assert.equal((await optimize(source, { ...options, width: w + 64 })).action, "original");
    }
});
