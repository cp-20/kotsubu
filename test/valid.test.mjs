// Valid files with unusual properties are converted, and others are refused
// for the right reason.
import assert from "node:assert/strict";
import { test } from "node:test";
import { deflateSync } from "node:zlib";
import { convert, metadata, optimize, KotsubuError } from "kotsubu";
import * as lite from "kotsubu/lite";
import sharp from "sharp";
import { animated, apng, apngOf, chunk, flat, flatJpeg, fullApng, movie, png, riff, squares, tiff } from "./inputs.mjs";

// Two files give the same result.
const same = async (file, other, options, name) => {
    const [a, b] = await Promise.all([file, other].map(x => convert(x, options)));
    assert(Buffer.from(a.data).equals(b.data), name);
};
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
    // In milliseconds, this is the first number with more than 16 bits.
    "a PNG file with a delay of 65,536 ms": [three([[8192, 125], [1, 10], [1, 10]], 1), 1, [65536, 100, 100]],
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

// The sum of many delays has more digits than those of a number in JavaScript or C.
test("frames of an AVIF file end at the right millisecond after thousands of years", async () => {
    const dot = Buffer.alloc(4, 255), n = 722;
    const { data } = await convert(apng(1, 1, Array.from({ length: n }, (_, i) => dot.map(x => x - i % 2)),
        Array.from({ length: n }, (_, i) => [i < n - 1 ? 1 : 2, 10]), 0), { format: "avif" });
    const file = Buffer.from(data), media = file.indexOf("mdhd"), times = file.indexOf("stts");
    // All frames but the last one have 2^32 - 4 units of 1 / 11 s, and that one has 6.
    assert.deepEqual([media + 24, times + 8, times + 12, times + 20].map(at => file.readUInt32BE(at)), [1000, 2, n - 1, 1]);
    file.writeUInt32BE(11, media + 24);
    file.writeUInt32BE(2 ** 32 - 4, times + 16);
    file.writeUInt32BE(6, times + 24);
    const [, delays] = timing((await convert(file)).data);
    assert.deepEqual([delays.length, new Set(delays.slice(0, -1)), delays.at(-1)], [n, new Set([0xffffff]), 545]);
});

test("an AVIF file plays as often as it can say", async () => {
    // The time of all plays together has 64 bits. These would take 2^31 * 10^10 ms.
    const dot = Buffer.alloc(4, 255), n = 600;
    const { data } = await convert(apng(1, 1, Array.from({ length: n }, (_, i) => dot.map(x => x - i % 2)),
        Array.from({ length: n }, () => [65535, 1]), 2 ** 31 - 1), { format: "avif" });
    const time = BigInt(n * 0xffffff), most = (2n ** 64n - 2n) / time;
    assert.equal(Buffer.from(data).readBigUInt64BE(Buffer.from(data).indexOf("mvhd") + 28), time * most);
    assert.deepEqual(await info(data), [1, 1, n]);
});

test("the same picture always gives the same file", async t => {
    const file = apng(16, 16, [1, 2, 3].map(x => Buffer.alloc(1024, x * 80)), [[1, 10], [1, 10], [1, 10]], 0), results = {};
    for (const later of [0, 5000]) {
        t.mock.method(Date, "now", () => performance.timeOrigin + later);
        for (const format of ["webp", "png", "avif"]) {
            const { data } = await convert(file, { format });
            assert.deepEqual(data, results[format] ??= data, format);
        }
    }
});

test("frames of an animation are reduced in the same way for all formats", async () => {
    // More than 64 rows for each new one
    const h = 130, frame = (from, to) => Buffer.concat(Array.from({ length: h }, (_, y) => Buffer.from([y % 7 * 30, y >= from && y < to ? 255 : 0, y, 255])));
    const file = apng(1, h, [frame(0, 0), frame(20, 45), frame(60, 65)], [[1, 10], [1, 10], [1, 10]], 0);
    for (const height of [1, 2, 3]) {
        const png = await convert(file, { format: "png", height });
        assert.deepEqual([png.width, png.height, png.frames], [1, height, 3]);
        await same(png.data, (await convert(file, { quality: 100, height })).data, { quality: 100 }, `${height} rows`);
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
const segment = (marker, data) => Buffer.concat([Buffer.from([255, marker, data.length + 2 >> 8, data.length + 2 & 255]), data]);
const jpegOf = (file, ...segments) => Buffer.concat([file.subarray(0, 2), ...segments, file.subarray(2)]);
const part = ([index, count, data]) => segment(0xe2, Buffer.concat([Buffer.from("ICC_PROFILE\0"), Buffer.from([index, count]), data]));
const jpegWith = (...parts) => jpegOf(flat.jpeg(60, 40), ...parts.map(part));
const icc = profile(132), odd = profile(133), forGray = Buffer.from(icc);
forGray.write("GRAY", 16);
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
    await same(more, file, { width: 30 });
});

test("a lossless WebP file with alpha may say that it has none", async () => {
    // "This is a hint and SHOULD NOT impact decoding" (RFC 9649, 3.4)
    const deny = file => {
        const copy = Buffer.from(file);
        for (let at = -1; (at = copy.indexOf("VP8L", at + 1)) >= 0;) copy[at + 12] &= ~16;
        assert(copy.compare(file));
        return copy;
    };
    const lossless = async file => Buffer.from((await convert(file, { quality: 100 })).data);
    const one = await lossless(png()), two = await lossless(strip(colors));
    for (const file of [one, animated(60, 40, [one]), animated(60, 40, [two, one, two])]) for (const options of [{ format: "png" }, { width: 30 }])
        await same(deny(file), file, options);
});

test("a PNG file whose animation has a single frame is a still picture", async () => {
    // An animation could have at most 2,097,152 pixels.
    for (const still of [flat.png(2000, 1100), flat.interlaced(2000, 1100)]) {
        const at = still.indexOf("IDAT") - 4;
        const header = Buffer.from(still.subarray(16, 24)), frame = Buffer.concat([Buffer.alloc(4), header, Buffer.alloc(14)]);
        const file = Buffer.concat([still.subarray(0, at), chunk("acTL", Buffer.from([0, 0, 0, 1, 0, 0, 0, 0])), chunk("fcTL", frame), still.subarray(at)]);
        assert.deepEqual(await info(file), [2000, 1100, 1]);
        await same(file, still, { width: 500 });
    }
});

/* ---- GIF ---- */

// A file with 2 × 1 pixels, and images with a few of them. Each color has a number and a code with three bits.
const [red, green, blue, gray] = [0, 1, 2, 3], palette = ["ff0000ff", "00ff00ff", "0000ffff", "090909ff"], none = "00000000";
const gif = (blocks, end = "3b") => Buffer.from("474946383961" + "02000100810000" + palette.map(x => x.slice(0, 6)).join("") + blocks.join("") + end, "hex");
const picture = (x, ...shown) => {
    const codes = [4, ...shown, 5].reduce((bits, code, i) => bits | code << 3 * i, 0), data = Buffer.from([codes, codes >> 8]).toString("hex");
    return `2c0${x}0000000${shown.length}00010000` + `0202${data}00`;
};
// An extension with the time and what happens to the image after it. The first color can be transparent.
const control = (time, disposal, transparent = 0) => Buffer.from([0x21, 0xf9, 4, disposal << 2 | transparent, time, 0, 0, 0]).toString("hex");
const empty = (x, y, w, h) => `2c0${x}000${y}000${w}000${h}0000` + "02012c00", text = "21010c" + "0000000008000800080801000454657874" + "00";
const unusual = {
    // The blocks, what the screens show, and their times
    "an image that is removed": [[control(4, 2), picture(0, red, green), control(5, 1), picture(1, blue)],
        [[palette[red], palette[green]], [none, palette[blue]]], [40, 50]],
    "an empty image at the start": [[control(4, 1), empty(0, 0, 0, 0), control(5, 1), picture(0, red, blue)],
        [[none, none], [palette[red], palette[blue]]], [40, 50]],
    "empty images at the edges": [[picture(0, red, blue), control(6, 3), empty(2, 0, 0, 1), control(7, 2), empty(0, 1, 2, 0), picture(0, gray)],
        [...Array(3).fill([palette[red], palette[blue]]), [palette[gray], palette[blue]]], [100, 60, 70, 100]],
    "a text": [[picture(0, green, green), control(5, 2, 1), text, picture(0, red, blue)],
        [[palette[green], palette[green]], [palette[red], palette[blue]]], [100, 100]],
};
for (const [name, [blocks, screens, times]] of Object.entries(unusual)) test(`a GIF file with ${name}`, async () => {
    const file = gif(blocks), other = apng(2, 1, screens.map(x => Buffer.from(x.join(""), "hex")), times.map(ms => [ms, 1000]), 1);
    assert.deepEqual(await info(file), [2, 1, screens.length]);
    for (const format of ["png", "webp"]) await same(file, other, { format, quality: 100 });
});

test("a GIF file with only an empty image", async () => {
    await same(gif([empty(1, 0, 1, 0)]), apng(2, 1, [Buffer.alloc(8)], [[1, 10]], 1), { format: "png" });
});

test("another byte between the blocks of a GIF file ends it, as in browsers", async () => {
    const images = [picture(0, red, green), picture(0, blue)];
    for (const end of ["00", "00" + images[0] + "3b", "ff"]) {
        await same(gif(images, end), gif(images));
        await same(gif(images.slice(1), end), gif(images.slice(1)));
        await assert.rejects(convert(gif([], end)), code("DECODE_FAILED"));
    }
});

/* ---- JPEG ---- */

const [sequential, progressive] = [0xc0, 0xc2];
// The first level of each square, and which gray that is
const row = shown => {
    const line = Buffer.from(shown.flatMap(x => Array(24).fill(x))), w = 8 * shown.length;
    return strip(Buffer.concat(Array(8).fill(line)), { 256: w, 257: 8, 278: 8 });
};

test("squares of a JPEG file can be much brighter than white", async () => {
    for (const marker of [sequential, progressive])
        await same(squares([2047, 0, -2047, 0, 60], { step: 255, marker }), row([255, 128, 0, 128, 255]), { format: "png" });
});

test("a progressive JPEG file can end after the averages of its squares", async () => {
    await same(squares([-60, 0, 60, 20, -20], { marker: progressive }), row([68, 128, 188, 148, 108]), { format: "png" });
});

test("a JPEG file can have harmless oddities", async () => {
    const jfif = major => segment(0xe0, Buffer.from([...Buffer.from("JFIF\0"), major, 1, 0, 0, 1, 0, 1, 0, 0]));
    const adobe = transform => segment(0xee, Buffer.from([...Buffer.from("Adobe"), 0, 100, 0, 0, 0, 0, transform]));
    const behind = (file, n) => Buffer.concat([file.subarray(0, -2), Buffer.alloc(n, 1), file.subarray(-2)]);
    for (const file of [flat.jpeg(60, 40), flat.progressive(60, 40), flat.rare(60, 40)]) for (const [name, odd] of Object.entries({
        "another version of JFIF": jpegOf(file, jfif(2)), "an unknown transform of Adobe": jpegOf(file, adobe(9)),
        "a byte behind the last scan": behind(file, 1), "99 bytes behind the last scan": behind(file, 99),
    })) for (const options of [{ format: "png" }, { width: 30 }]) await same(odd, file, options, name);
    // A sequential file has all levels, whatever the header of the scan says.
    const file = squares([1, 2, 3]), end = file.indexOf(Buffer.from([255, 0xda])) + 8;
    await same(Buffer.from(file).fill(0, end, end + 1), file, { format: "png" });
});

test("lossless JPEG files and those with unusual depths or sampling factors", async () => {
    const gray = await convert(flat.jpeg(60, 40), { format: "png" });
    for (const options of [
        { sampling: [[3, 1], [2, 1], [1, 1]] },
        { bits: 12 }, { bits: 12, progressive: true }, { bits: 12, sampling: [[1, 1]] }, { bits: 12, sampling: [[4, 1], [1, 1], [2, 1]] },
        ...[8, 12, 16].map(bits => ({ lossless: true, bits, sampling: [[1, 1]] })),
        { lossless: true, sampling: [[2, 2], [1, 1], [1, 1]] }, { lossless: true, alone: true, bits: 16 },
    ]) {
        const { data } = await convert(flatJpeg(60, 40, options), { format: "png" });
        assert.deepEqual(data, gray.data, JSON.stringify(options));
    }
});

test("there can be more bytes FF in front of the start of a JPEG file, as of any marker", async () => {
    const more = (n, file) => Buffer.concat([Buffer.alloc(n, 255), file]);
    for (const file of [flat.jpeg(60, 40), flat.progressive(60, 40), flat.rare(60, 40)]) for (const n of [1, 1000]) {
        await same(more(n, file), file, { width: 30 }, `${n} bytes`);
        const { data, action } = await optimize(more(n, file));
        assert.deepEqual([data, action], [(await convert(file)).data, "encoded"]);
        assert.deepEqual({ ...await metadata(more(n, file)), byteLength: file.length }, await metadata(file));
    }
    for (const file of [Buffer.alloc(99, 255), more(9, Buffer.of(0xd8, 0)), more(9, Buffer.of(0xd9, 255)), flat.jpeg(60, 40).subarray(1)])
        await assert.rejects(convert(file), code("UNSUPPORTED_FORMAT"));
});

test("metadata of a JPEG file", async () => {
    const turned = segment(0xe1, Buffer.from("457869660000" + "49492a0008000000" + "0100" + "1201" + "0300" + "01000000" + "06000000" + "00000000", "hex"));
    const xmp = segment(0xe1, Buffer.from("http://ns.adobe.com/xap/1.0/\0")), parts = [[2, 2, icc.subarray(90)], [1, 2, icc.subarray(0, 90)]].map(part);
    // For other programs. Memory for all of them would not be there.
    const more = Buffer.from("ffe10002".repeat(2_000_000), "hex");
    for (const marker of [sequential, progressive]) {
        const file = jpegOf(squares([1, 2, 3], { marker }), xmp, parts[0], turned, parts[1]);
        assert.deepEqual(await info(file), [8, 24, 1]);
        const { data } = await convert(file);
        assert.deepEqual(await info(data), [8, 24, 1]);
        assert(Buffer.from(data).includes(icc));
        await same(jpegOf(file, more), file);
    }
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
    "16 bits per ink": strip(pairs(pixels.map((x, i) => i % 4 === 3 ? 0 : 255 - x)), { 258: 16, 262: 5, 277: 4 }),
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

// Tiles can be larger than any picture that kotsubu reads.
test("read a TIFF file with a wide or high WebP tile", async () => {
    for (const [w, h] of [[8208, 16], [16368, 16], [16, 16368]]) {
        const tile = flat.webp(w, h);
        const file = tiff({ ...size, 257: 10, 256: 12, 259: 50001, 277: 3, 322: w, 323: h, 324: 8, 325: tile.length }, tile);
        const result = await lite.convert(file, { format: "png" });
        assert.deepEqual([result.width, result.height], [12, 10]);
    }
});

// The same kind of file with values of any type, [tag, type, values], with both orders of
// bytes, and with the larger numbers of BigTIFF files. Its data starts at byte 16.
const [BYTE, SHORT, LONG, UNDEFINED] = [1, 3, 4, 7];
function tiffOf(tags, data, big, large) {
    const number = (n, size) => {
        const all = Buffer.alloc(8);
        all[big ? "writeBigUInt64BE" : "writeBigUInt64LE"](BigInt(n));
        return big ? all.subarray(8 - size) : all.subarray(0, size);
    };
    const wide = large ? 8 : 4, start = 16 + data.length, more = [];
    let free = start + (large ? 8 : 2) + tags.length * (4 + 2 * wide) + wide;
    const list = tags.map(([tag, type, values]) => {
        const all = Buffer.concat([...values].map(n => number(n, { [SHORT]: 2, [LONG]: 4 }[type] ?? 1)));
        const place = all.length > wide ? number(free, wide) : Buffer.concat([all, Buffer.alloc(wide - all.length)]);
        if (all.length > wide) more.push(all), free += all.length;
        return Buffer.concat([number(tag, 2), number(type, 2), number(values.length, wide), place]);
    });
    const head = Buffer.concat([Buffer.from(big ? "MM" : "II"), number(large ? 43 : 42, 2), ...large ? [number(8, 2), number(0, 2)] : [], number(start, wide), Buffer.alloc(8)]);
    return Buffer.concat([head.subarray(0, 16), data, number(tags.length, large ? 8 : 2), ...list, Buffer.alloc(wide), ...more]);
}

test("a TIFF file can have tags that the picture doesn't need", async () => {
    const picture = [[256, SHORT, [60]], [257, SHORT, [40]], [258, SHORT, [8, 8, 8]], [259, SHORT, [1]], [262, SHORT, [2]],
        [273, LONG, [0, 1].map(i => 16 + 3600 * i)], [277, SHORT, [3]], [278, SHORT, [20]], [279, LONG, [3600, 3600]]];
    const color = [34675, UNDEFINED, icc], much = [34675, UNDEFINED, Buffer.concat([icc, Buffer.alloc(300000)])];
    // Copyright, a tag that nobody knows, another width, and other places of the strips
    const needless = [[33432, BYTE, Buffer.alloc(99, 65)], [50000, LONG, Array(9).fill(7)], [256, SHORT, [30]], [273, LONG, [20, 20]]];
    for (const big of [false, true]) for (const large of [false, true]) {
        const file = (...tags) => tiffOf([...picture, ...tags], colors, big, large);
        await same(file(), strip(colors), { format: "png" });
        await same(file(...needless, ...needless), file(), { format: "png" });
        await same(file(much), file());
        await same(file(...needless, color, color), file(color));
        assert(Buffer.from((await convert(file(...needless, color))).data).includes(icc));
    }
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
        // Long ones, up to the size that an SVG file can have
        " ".repeat(99999) + drawing(), `<!--${"- ".repeat(500000)}-->${drawing()}`, "<!-- -->".repeat(9999) + drawing(),
        `${type} [<!ENTITY a '${"]>".repeat(99999)}'>]>${drawing()}`,
    ]) assert.deepEqual(await render(text), expected, text.slice(0, 200));
});

test("other text with an SVG element is not an SVG file", async () => {
    for (const text of [`<html>${drawing()}</html>`, `<!DOCTYPE html>${drawing()}`, `<!-- ${drawing()} -->`, `<?php ${drawing()} ?>`,
        `<!DOCTYPE svg [ ${drawing()}`, `text ${drawing()}`, "<svgs/>", "<!DOCTYPE svg>", `<!--${" ".repeat(99999)}${drawing()} -->`,
        `${" ".repeat(99999)}text ${drawing()}`, "<!-".repeat(2000000), "<!DOCTYPE svg [" + "<".repeat(8000000)])
        await assert.rejects(convert(new TextEncoder().encode(text)), code("UNSUPPORTED_FORMAT"), text.slice(0, 200));
});

/* ---- AVIF ---- */

test("the first box of an AVIF file can be long, or have a size with 64 bits", async () => {
    const file = Buffer.from((await convert(png(), { format: "avif", quality: 100 })).data);
    const size = file.readUInt32BE(), brands = ["avif", "\0\0\0\0", "avif", "mif1"].map(x => Buffer.from(x, "latin1"));
    assert.deepEqual([file.toString("latin1", 4, 8), size], ["ftyp", 32]);
    const wide = Buffer.concat([Buffer.of(0, 0, 0, 1), Buffer.from("ftyp"), Buffer.of(0, 0, 0, 0, 0, 0, 0, 32), ...brands, file.subarray(32)]);
    await same(wide, file, { format: "png" });

    // Its own brand is the last one of many. All other places in the file move.
    const others = 2000, long = Buffer.concat([file.subarray(0, 8), Buffer.from("mif1\0\0\0\0"), Buffer.from("none".repeat(others)), file.subarray(16)]);
    long.writeUInt32BE(size + 4 * others);
    const iloc = long.indexOf("iloc"), items = long.readUInt16BE(iloc + 10);
    // Each item has a number, its file, the number of its parts, and one part with a place and a size.
    assert.deepEqual([long.readUInt32BE(iloc + 4), long.readUInt16BE(iloc + 8)], [0, 0x4400]);
    for (let i = 0, at = iloc + 12; i < items; i++, at += 14) {
        assert.equal(long.readUInt16BE(at + 4), 1);
        long.writeUInt32BE(long.readUInt32BE(at + 6) + 4 * others, at + 6);
    }
    await same(long, file, { format: "png" });
    assert.equal((await metadata(long)).format, "avif");
});

/* ---- Refused files ---- */

test("unsupported files are not called damaged or too large", async () => {
    const data = Buffer.alloc(8 * 2400);
    for (const more of [
        { 258: 12, 262: 1, 277: 1 }, { 258: 32, 262: 1, 277: 1 }, { 258: 16, 262: 1, 277: 1, 339: 2 }, { 258: 64, 262: 1, 277: 1, 339: 3 },
        { 259: 50000 }, { 259: 34925 }, { 259: 34887 },
    ]) for (const size of [{}, { 256: 9000, 257: 9000 }])
        await assert.rejects(convert(strip(data, { ...more, ...size })), code("UNSUPPORTED_FORMAT"), JSON.stringify({ ...more, ...size }));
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
    ["jpeg", 16384, 12800], ["progressive", 16384, 12800], ["png", 16384, 3200], ["png", 3200, 16384],
    ["webp", 8192, 6400], ["gif", 4000, 3000], ["tiffFax", 16384, 3200], ["animated", 3000, 2000, 2], ["movie", 4000, 3000, 2],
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
    const large = flat.rare(6400, 5000);
    await assert.rejects(convert(large, { width: 2500 }), code("LIMIT_EXCEEDED"));
    assert.equal((await optimize(large, { width: 2500 })).action, "original");
});

for (const kind of ["png", "webp", "tiffFax"]) test(`a ${kind} file with 50 megapixels can become a large picture`, async () => {
    for (const [w, h, options, size] of [[8192, 6400, { width: 2770 }, [2770, 2164]], [8192, 6400, { width: 2770, format: "jpeg" }, [2770, 2164]], [16368, 3200, { width: 5000 }, [5000, 977]], [3200, 16368, { height: 5000, format: "png" }, [977, 5000]], [9000, 40, { width: 8192 }, [8192, 36]], [16368, 1, { width: 2 }, [2, 1]], [8192, 1, { width: 1 }, [1, 1]]]) {
        const { data, width, height } = await convert(flat[kind](w, h), options);
        assert.deepEqual([width, height], size, `${w} × ${h}`);
        const { channels } = await sharp(data).stats();
        for (const { min, max } of channels) assert(max - min <= 2, `${w} × ${h} isn't flat: ${min} to ${max}`);
    }
    if (kind !== "webp") for (const [w, h] of [[16385, 1], [1, 16385]]) await assert.rejects(convert(flat[kind](w, h), { width: 1, height: 1 }), code("LIMIT_EXCEEDED"));
    // The result has the usual limits.
    await assert.rejects(convert(flat[kind](8193, 2)), code("LIMIT_EXCEEDED"));
});

test("an interlaced PNG file with many pixels needs the memory for them", async () => {
    assert.equal((await convert(flat.interlaced(5000, 4000), { width: 1000 })).width, 1000);
    const file = flat.interlaced(8192, 6400);
    await assert.rejects(convert(file, { width: 1000 }), code("LIMIT_EXCEEDED"));
    assert.equal((await optimize(file, { width: 1000 })).action, "original");
});

test("the largest results", async () => {
    const source = flat.jpeg(8000, 6000);
    for (const [options, w, h] of [
        [{}, 2828, 2121], [{ quality: 90 }, 2828, 2121], [{ quality: 100 }, 1788, 1341], [{ format: "png" }, 2828, 2121], [{ format: "jpeg", quality: 100 }, 2828, 2121],
        [{ format: "avif" }, 2828, 2121], [{ format: "avif", quality: 90 }, 2828, 2121], [{ format: "avif", quality: 100 }, 1788, 1341],
    ]) {
        const result = await convert(source, { ...options, width: w });
        assert.deepEqual([result.width, result.height], [w, h]);
        await assert.rejects(convert(source, { ...options, width: w + 64 }), code("LIMIT_EXCEEDED"));
        assert.equal((await optimize(source, { ...options, width: w + 64 })).action, "original");
    }
});

test("all frames of a PNG file use the chunks behind the first frame control", async () => {
    const palette = chunk("PLTE", Buffer.from(Array.from({ length: 48 }, (_, i) => i * 91 & 255))), alpha = chunk("tRNS", Buffer.from([0, 90, 255]));
    const color = chunk("iCCP", Buffer.concat([Buffer.from("x\0\0"), deflateSync(icc)]));
    const file = apngOf(60, 40, { type: 3, chunks: [color, palette, alpha], frames: [1, 2, 3].map(i => ({ x: 0, y: 0, w: 60, h: 40, delay: 1, unit: 10, gone: 0, blend: 0,
        rows: Buffer.from(Array.from({ length: 61 * 40 }, (_, k) => k % 61 ? (k * i >> 2) % 16 : 0)) })) });
    const parts = [];
    for (let at = 8, end; at < file.length; at = end) parts.push(file.subarray(at, end = at + 12 + file.readUInt32BE(at)));
    const [header, control, ...rest] = parts, first = rest.findIndex(x => x.includes("fcTL"));
    const moved = Buffer.concat([file.subarray(0, 8), header, rest[first], control, ...rest.slice(0, first), ...rest.slice(first + 1)]);
    for (const options of [{ quality: 100 }, { format: "png" }]) await same(moved, file, options);
    assert(Buffer.from((await convert(moved)).data).includes(icc));
});

test("an animation of opaque frames that leave a part of the canvas empty says that it has alpha", async () => {
    const frame = (x, w, color) => ({ x, y: 4, w, h: 9, delay: 1, unit: 10, gone: 0, blend: 0,
        rows: Buffer.alloc(9 * (3 * w + 1), Buffer.concat([Buffer.alloc(1), Buffer.alloc(3 * w, color)])) });
    const all = { ...frame(0, 60, 9), y: 0, h: 40, rows: Buffer.concat(Array(40).fill(Buffer.concat([Buffer.alloc(1), Buffer.alloc(180, 9)]))) };
    const alpha = async (frames, quality) => (await convert(apngOf(60, 40, { type: 2, poster: all.rows, frames }), { quality })).data[20] >> 4 & 1;
    for (const quality of [80, 100]) {
        assert.equal(await alpha([frame(8, 20, 50), frame(20, 30, 90)], quality), 1);
        assert.equal(await alpha([all, frame(20, 30, 90)], quality), 0);
    }
});

// A profile for gray isn't kept, but it counts for the frames nevertheless.
for (const [name, type, samples, data] of [["the color profile", 6, 4, icc], ["a profile for gray", 4, 2, forGray]])
    test(`${name} of a PNG file replaces its gamma value in all frames`, async () => {
        const color = chunk("iCCP", Buffer.concat([Buffer.from("x\0\0"), deflateSync(data)])), gamma = chunk("gAMA", Buffer.from([0, 0, 200, 0]));
        const line = 60 * samples;
        const file = (...chunks) => apngOf(60, 40, { type, chunks, frames: [1, 2, 3].map(i => ({ x: 0, y: 0, w: 60, h: 40, delay: 1, unit: 10, gone: 0, blend: 0,
            rows: Buffer.concat(Array.from({ length: 40 }, (_, y) => Buffer.concat([Buffer.alloc(1), pixels.subarray(line * y, line * (y + 1)).map(x => x >> i | 1)]))) })) });
        await same(file(gamma, color), file(color), { quality: 100 });
        const [corrected, plain] = await Promise.all([file(gamma), file()].map(x => convert(x, { quality: 100 })));
        assert(!Buffer.from(corrected.data).equals(plain.data));
    });

// One frame has nearly all of the data, so its copy is nearly as large as the file.
const color = chunk("iCCP", Buffer.concat([Buffer.from("x\0\0"), deflateSync(profile(2 ** 18))]));
const full = {
    "": { full: 1, type: 6 },
    " whose first frame is the largest": { full: 0, chunks: [color] },
    " with a color profile": { full: 1, chunks: [color] },
    " with 16 bits and a gamma value": { full: 1, depth: 16, chunks: [chunk("gAMA", Buffer.from([0, 0, 200, 0]))] },
};
for (const [name, options] of Object.entries(full)) test(`there is enough memory for an animated PNG file of 8 MiB${name}`, async () => {
    const file = fullApng(1448, 1448, options);
    assert.equal(file.length, 2 ** 23);
    assert.deepEqual(await info((await convert(file, { width: 1447, quality: 100 })).data), [1447, 1447, 3]);
});

test("an animation has room for all of its frames even if they are noise", async () => {
    // Lossy pictures with a single row need more bytes than their pixels.
    const width = 2968, frames = 1000;
    let seed = 1;
    const some = () => (seed = Math.imul(1664525, seed) + 1013904223 >>> 0) >>> 21;
    const noise = Array.from({ length: 10 }, () => Buffer.from(Array.from({ length: width }, some).flatMap(x =>
        [255 * (x & 1), 255 * (x >> 1 & 1), 255 * (x >> 2 & 1), x >> 3 || 1])));
    const file = apng(width, 1, Array.from({ length: frames }, (_, i) => noise[i % 10]), Array(frames).fill([1, 10]), 0);
    const { data } = await convert(file, { quality: 99 });
    assert(data.length <= frames * (4 * width + 128) + 1024, `${data.length} bytes`);
    assert.deepEqual(await info(data), [width, 1, frames]);
});

test("an animation has at most 12 MiB with its color profile", async () => {
    const most = 12 << 20, bounds = { quality: 100 };
    // Noise without loss needs much more space than the lossy frames of the source.
    const [a, b] = await Promise.all([1, 2].map(async seed => {
        const noise = Buffer.from(Uint32Array.from({ length: 192 * 256 }, () => seed = Math.imul(1664525, seed) + 1013904223).buffer);
        return Buffer.from((await convert(strip(noise, { 256: 256, 257: 256, 278: 256 }))).data);
    }));
    const file = n => animated(256, 256, Array.from({ length: n }, (_, i) => i % 2 ? a : b));
    const [two, four] = await Promise.all([2, 4].map(async n => (await convert(file(n), bounds)).data.length));
    // What is left is less than another frame, and the profile is larger than one.
    const longest = file(2 + Math.floor((most - two) / ((four - two) / 2)));
    const { data } = await convert(longest, bounds), color = profile(1 << 18);
    assert(data.length <= most && data.length + color.length > most);
    const more = Buffer.concat([longest.subarray(0, 30), riff("ICCP", color), longest.subarray(30)]);
    more[20] |= 32;
    more.writeUInt32LE(more.length - 8, 4);
    await assert.rejects(convert(more, bounds), code("LIMIT_EXCEEDED"));
});
