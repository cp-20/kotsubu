// JPEG sources that optimize() writes again with other scans and codes: the same pixels, in fewer bytes
import assert from "node:assert/strict";
import test from "node:test";
import sharp from "sharp";
import { convert, metadata, optimize as optimizeGiven } from "kotsubu";
import { Kotsubu } from "kotsubu/custom";
import readJpeg from "kotsubu/read/jpeg";
import writeWebp from "kotsubu/write/webp";
import { all as profiles, profileIn, profileWith, same as srgb, saysSame, withoutProfile, withProfile } from "./properties/profiles.mjs";
import { wide } from "../native/test/wide.mjs";
const optimize = wide(optimizeGiven);

/** A picture with areas, lines and some noise. Its pixels are always the same. */
function picture(width, height, noise = 24) {
    const data = Buffer.alloc(3 * width * height);
    let random = 1;
    for (let y = 0, i = 0; y < height; y++) for (let x = 0; x < width; x++) for (let c = 0; c < 3; c++) {
        random = random * 48271 % 0x7fffffff;
        data[i++] = Math.max(0, Math.min(255, 128 + 90 * Math.sin((x + 40 * c) / 37) * Math.cos(y / 29) + (x >> 5 ^ y >> 5 & 3 ? 0 : 40) + random % noise - noise / 2));
    }
    return sharp(data, { raw: { width, height, channels: 3 } });
}
// sharp would change the colors by the profile, and rounding makes a difference between two that say the same.
const pixels = file => sharp(withoutProfile(Buffer.from(file))).rotate().raw().toBuffer();
// Showing the difference of two large buffers would take minutes.
const samePixels = async (a, b) => assert((await pixels(a)).equals(await pixels(b)), "other pixels");
const jpeg = (options, width = 500, height = 380) => picture(width, height).jpeg({ quality: 60, optimizeCoding: false, ...options });
/** The markers in front of the first scan, and how many scans there are */
function markers(file) {
    const found = [];
    for (let i = 2; i < file.length - 1;) {
        if (file[i] !== 0xff || !file[i + 1] || file[i + 1] === 0xff || (file[i + 1] & 0xf8) === 0xd0) { i++; continue; }
        found.push(file[i + 1]);
        if (file[i + 1] === 0xd9) break;
        i += 2 + (file[i + 2] << 8 | file[i + 3]);
    }
    return found;
}

test("lossless: true writes a JPEG source again with the same pixels", async () => {
    for (const options of [{}, { chromaSubsampling: "4:4:4" }, { progressive: true }, { quality: 95, mozjpeg: true }]) {
        const source = await jpeg(options).toBuffer(), exact = { lossless: true, effort: "small" }, result = await optimize(source, exact);
        await samePixels(result.data, source);
        assert(result.data.length <= source.length);
        if (result.action === "original") continue;
        const { action, format, contentType, width, height, frames } = result;
        assert.deepEqual({ action, format, contentType, width, height, frames }, { action: "repacked", format: "jpeg", contentType: "image/jpeg", width: 500, height: 380, frames: 1 });
        // Once more, it doesn't grow, and the pixels stay.
        const again = await optimize(result.data, exact);
        assert(again.data.length <= result.data.length);
        await samePixels(again.data, source);
    }
    assert.equal((await optimize(await jpeg().toBuffer(), { lossless: true })).action, "repacked");
});

test("What tells how a picture looks stays, and the rest goes", async () => {
    const source = await jpeg().withMetadata({ orientation: 6 }).withExif({ IFD0: { Artist: "Nobody".repeat(200), Orientation: "6" } }).withIccProfile("p3").toBuffer();
    const result = await optimize(source, { lossless: true }), before = await sharp(source).metadata(), after = await sharp(result.data).metadata();
    assert.equal(result.action, "repacked");
    assert.deepEqual([result.width, result.height], [380, 500]);
    assert.equal(after.orientation, 6);
    assert(saysSame(after.icc, before.icc));
    assert(!Buffer.from(result.data).includes("Nobody"));
    await samePixels(result.data, source);
    const { width, height } = await metadata(result.data);
    assert.deepEqual([width, height], [380, 500]);
});

test("Files that have to stay as they are come back as they are", async () => {
    const source = await jpeg().toBuffer(), same = async (file, options = { lossless: true }) => {
        const result = await optimize(file, options);
        assert.equal(result.action, "original");
        assert.deepEqual(result.data, new Uint8Array(file));
    };
    // Without its end
    await same(source.subarray(0, source.length * 0.7 | 0));
    // Several pictures in one file, and a gain map in the description
    const withSegment = (marker, data) => Buffer.concat([source.subarray(0, 2), Buffer.from([0xff, marker, data.length + 2 >> 8, data.length + 2 & 255]), data, source.subarray(2)]);
    await same(withSegment(0xe2, Buffer.from("MPF\0II*\0\x08\0\0\0")));
    await same(withSegment(0xe2, Buffer.from("urn:iso:std:iso:ts:21496:-1\0\0\0\0\0")));
    await same(withSegment(0xe1, Buffer.from('http://ns.adobe.com/xap/1.0/\0<x xmlns:hdrgm="http://ns.adobe.com/hdr-gain-map/1.0/"/>')));
    assert.equal((await optimize(withSegment(0xe1, Buffer.from("http://ns.adobe.com/xap/1.0/\0<x/>")), { lossless: true })).action, "repacked");
    // It has the best scans already.
    await same((await optimize(source, { lossless: true })).data);
});

test("optimize() without losses takes little time or none, unless the caller wants the smallest file", async () => {
    // A new encoding with Q100 is larger than these.
    const little = await jpeg({}, 300, 200).toBuffer(), large = await jpeg({ quality: 90 }, 1200, 900).toBuffer(), worst = { format: "jpeg", quality: 100 };
    assert.equal((await optimize(little, worst)).action, "repacked");
    assert.equal((await optimize(little, { ...worst, effort: "fast" })).action, "original");
    assert.equal((await optimize(large, worst)).action, "original");
    // More time is enough for that, and less leaves it out.
    for (const [cpuMs, action] of [[10, "original"], [1000, "repacked"], [Infinity, "repacked"]]) assert.equal((await optimize(large, { ...worst, cpuMs })).action, action);
    assert.equal((await optimize(large, { ...worst, effort: "small", cpuMs: 10 })).action, "original");
    assert.equal((await optimize(little, { ...worst, cpuMs: 0.1 })).action, "original");
    const small = await optimize(large, { ...worst, effort: "small" });
    assert.equal(small.action, "repacked");
    await samePixels(small.data, large);
    // The caller asked for a file without several scans.
    assert.equal((await optimize(little, { ...worst, format: "baseline-jpeg" })).action, "original");
    // A new encoding is much smaller.
    assert.equal((await optimize(large, { quality: 30, effort: "small" })).action, "encoded");
    assert(markers(small.data).filter(m => m === 0xda).length > 3);
});

test("lossless: true follows the effort, too", async () => {
    const little = await jpeg({}, 300, 200).toBuffer(), large = await jpeg({ quality: 90 }, 1200, 900).toBuffer(), action = async (file, effort) => (await optimize(file, { lossless: true, effort })).action;
    assert.deepEqual([await action(little, "fast"), await action(little, "balanced"), await action(little, "small")], ["original", "repacked", "repacked"]);
    assert.deepEqual([await action(large, "fast"), await action(large, "balanced"), await action(large, "small")], ["original", "original", "repacked"]);
});

test("An entry that cannot write JPEG files returns the original", async () => {
    const source = await jpeg({}, 300, 200).toBuffer(), { optimize: optimizeToWebp } = new Kotsubu({ formats: [readJpeg, writeWebp] });
    for (const options of [{ lossless: true }, { lossless: true, effort: "small" }, { quality: 100 }]) {
        const result = await optimizeToWebp(source, options);
        assert.equal(result.action, "original");
        assert.deepEqual(result.data, new Uint8Array(source));
    }
});

test("The color profile says the same, in fewer bytes", async () => {
    const source = await jpeg({}, 300, 200).toBuffer();
    for (const [name, values] of Object.entries(profiles)) {
        const profile = profileWith(values), result = await optimize(withProfile(source, profile), { lossless: true }), found = profileIn(Buffer.from(result.data));
        assert.equal(result.action, "repacked");
        if (name in srgb) assert(!found, name);
        else assert(saysSame(found, profile), name);
    }
    // Such a profile has 3 KB, or less here.
    const mac = withProfile(source, profileWith({ ...profiles["a screen of a Mac"], curve: "table" }));
    assert(profileIn(Buffer.from((await optimize(mac, { lossless: true })).data)).length < 400);
});

test('format: "auto" only gives a repacked file to those who accept JPEG', async () => {
    const source = await jpeg({ quality: 30 }, 300, 200).toBuffer(), action = async options => (await optimize(source, { format: "auto", quality: 99, ...options })).action;
    assert.equal(await action({ accept: ["avif", "webp", "jpeg"] }), "repacked");
    assert.equal(await action({ accept: ["webp"] }), "encoded");
    assert.equal(await action({ accept: ["webp"], lossless: true }), "encoded");
    assert.equal(await action({ accept: ["webp", "jpeg"], lossless: true }), "repacked");
});

test("convert() never repacks", async () => {
    const source = await jpeg().toBuffer();
    assert.equal((await convert(source, { format: "jpeg", quality: 100 })).action, "encoded");
});
