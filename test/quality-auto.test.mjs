import assert from "node:assert/strict";
import { test } from "node:test";
import sharp from "sharp";
import { convert as convertGiven, metadata, optimize as optimizeGiven, KotsubuError } from "kotsubu";
import { movie } from "./inputs.mjs";
import { enough } from "../src/engine/options.mjs";
import { wide } from "../native/test/wide.mjs";
const convert = wide(convertGiven), optimize = wide(optimizeGiven);

// Smooth hills with some noise, or flat areas with a few sharp edges
function pixels(width, height, noise, flat) {
    const data = Buffer.alloc(3 * width * height);
    let seed = 1;
    for (let i = 0; i < data.length; i++) {
        seed = Math.imul(seed, 1103515245) + 12345 >>> 0;
        const at = Math.floor(i / 3), x = at % width, y = Math.floor(at / width);
        data[i] = flat ? (x % 90 < 45) === (y % 70 < 35) ? 240 - 60 * (i % 3) : 40 + (seed >>> 24) % (noise + 1)
            : 110 + 50 * Math.sin(x / 19 + i % 3) + 40 * Math.cos(y / 23) + (seed >>> 24) % (noise + 1);
    }
    return sharp(data, { raw: { width, height, channels: 3 } });
}
const same = (a, b) => Buffer.compare(Buffer.from(a.data), Buffer.from(b.data)) === 0;

for (const [format, least, most] of [["webp", 50, 88], ["avif", 45, 80]]) test(`quality auto gives a still ${format} picture one of the qualities from ${least} to ${most}`, async () => {
    // AVIF files never are lossless below Q100.
    const found = new Set(), exactness = format === "webp" ? { lossless: false } : {};
    for (const [noise, flat] of [[0, true], [12, false], [60, false]]) {
        const picture = pixels(400, 300, noise, flat);
        for (const file of [await picture.clone().png().toBuffer(), await picture.clone().jpeg({ quality: 95 }).toBuffer()]) {
            const auto = await convert(file, { format, quality: "auto", ...exactness });
            let quality = least;
            while (quality <= most && !same(auto, await convert(file, { format, quality, ...exactness }))) quality++;
            assert(quality <= most, "no quality gives this file");
            found.add(quality);
            assert(same(auto, await convert(file, { format, quality: "auto", ...exactness })), "the same call gives the same file");
        }
    }
    assert(found.size > 1, "different pictures need different qualities");
});

test("quality auto also chooses the colors of a still JPEG picture, unless the caller does", async () => {
    const found = new Set(), ways = new Set();
    // Red and blue stripes of one pixel need the color of each pixel.
    const stripes = sharp(Buffer.from(Array.from({ length: 3 * 320 * 240 }, (_, i) => [[230, 20, 30], [20, 40, 220]][Math.floor(i / 3) % 320 >> 1 & 1][i % 3])), { raw: { width: 320, height: 240, channels: 3 } });
    for (const picture of [pixels(400, 300, 0, true), pixels(400, 300, 12, false), pixels(400, 300, 60, false), stripes])
        for (const [format, colors] of [["jpeg", "auto"], ["jpeg", "simple"], ["jpeg", "fine"], ["baseline-jpeg", "auto"]]) {
            const file = await picture.clone().png().toBuffer(), auto = await convert(file, { format, quality: "auto", colors }), matches = [];
            for (const own of colors === "auto" ? ["simple", "fine"] : [colors])
                for (let quality = 60; quality <= 88; quality++)
                    if (same(auto, await convert(file, { format, quality, colors: own }))) matches.push([quality, own]);
            assert(matches.length, `no quality gives this ${format} file with ${colors}`);
            found.add(matches[0][0]);
            if (colors === "auto") ways.add(matches[0][1]);
        }
    assert(found.size > 1, "different pictures need different qualities");
    assert.deepEqual([...ways].sort(), ["fine", "simple"]);
});

test("a source that has lost something only gets the color of each pixel if it needs more than Q82, and others from Q77 on", async () => {
    // Hills with thin red lines
    const width = 400, height = 300, data = Buffer.alloc(3 * width * height);
    let seed = 1;
    for (let i = 0; i < data.length; i++) {
        seed = Math.imul(seed, 1103515245) + 12345 >>> 0;
        const x = Math.floor(i / 3) % width, y = Math.floor(i / 3 / width), line = (x + y) % 30 < 2 ? [100, -50, -50][i % 3] : 0;
        data[i] = 120 + 40 * Math.sin(x / 19 + y / 31) + line + (seed >>> 24) % 5;
    }
    const picture = sharp(data, { raw: { width, height, channels: 3 } }), whole = { chromaSubsampling: "4:4:4" };
    const choice = async file => {
        const auto = await convert(file, { format: "jpeg" });
        for (const colors of ["simple", "fine"]) for (let quality = 60; quality <= 88; quality++)
            if (same(auto, await convert(file, { format: "jpeg", quality, colors }))) return [colors, quality];
        assert.fail("no quality gives this file");
    };
    // Pixels of a JPEG file with the four colors of printers don't come as planes.
    for (const [kind, lossy] of [["webp", picture.clone().webp({ quality: 90 })], ["jpeg", picture.clone().toColourspace("cmyk").jpeg({ quality: 92, ...whole })], ["avif", picture.clone().avif({ quality: 80, ...whole })]]) {
        const file = await lossy.toBuffer(), [colors, quality] = await choice(file);
        assert(colors === "simple" && quality > 76 && quality <= 82, `${kind}: Q${quality}, ${colors}`);
        // The same pixels in files without losses
        const png = Buffer.from((await convert(file, { format: "png" })).data);
        for (const exact of [png, await sharp(png).webp({ lossless: true }).toBuffer()]) assert.equal((await choice(exact))[0], "fine", `the pixels of the ${kind} file`);
    }
});

test("dpr multiplies the sides, and only changes the quality if nobody has set one", async () => {
    const file = await pixels(900, 600, 30, false).png().toBuffer();
    for (const format of ["webp", "avif", "jpeg", "png"]) {
        const twice = await convert(file, { width: 360, dpr: 2, format }), wide = await convert(file, { width: 720, format });
        assert.deepEqual([twice.width, twice.height], [720, 480]);
        if (format === "png") assert(same(twice, wide));
        else assert(twice.data.length < 0.8 * wide.data.length, `${format}: ${twice.data.length} bytes instead of ${wide.data.length}`);
        assert(same(wide, await convert(file, { width: 720, dpr: 1, format })), "1 is the default");
        assert(same(await convert(file, { width: 720, format, quality: 70 }), await convert(file, { width: 360, dpr: 2, format, quality: 70 })), format);
        // The denser the screen, the fewer bytes
        const sizes = [];
        for (const dpr of [1, 1.25, 1.5, 2, 3]) sizes.push((await convert(file, { width: 720 / dpr, dpr, format })).data.length);
        if (format !== "png") assert(sizes.every((size, i) => !i || size <= sizes[i - 1]), `${format}: ${sizes}`);
    }
    for (const [dpr, width, all] of [[1.5, 101, 152], [2.5, 200, 500], [4, 100, 400]]) assert.equal((await convert(file, { width, dpr })).width, all);
    assert.equal((await metadata(file, { height: 100, dpr: 2 })).height, 200);
});

test("an animation for a dense screen has more pixels, and the quality that it would have with a larger width", async () => {
    const file = movie(), { width } = await metadata(file);
    for (const options of [{}, { format: "avif" }, { accept: ["avif", "webp"] }])
        assert(same(await convert(file, { width: width / 2, dpr: 2, ...options }), await convert(file, { width, ...options })), JSON.stringify(options));
});

test("how dense a screen is for a picture follows from its pixels, also if there are fewer than somebody asked for", async () => {
    const file = await pixels(600, 400, 30, false).png().toBuffer();
    for (const format of ["webp", "avif", "jpeg"]) {
        const few = await convert(file, { width: 400, dpr: 3, format });
        assert.equal(few.width, 600);
        assert(same(few, await convert(file, { width: 400, dpr: 1.5, format })), format);
        // Nothing is left of it here, and without a side it counts for the picture as it is.
        assert(same(await convert(file, { width: 600, dpr: 2, format }), await convert(file, { format })), format);
        assert(same(await convert(file, { dpr: 2, format }), await convert(file, { width: 300, dpr: 2, format })), format);
    }
});

test("without a quality, rare colors at the edges of a lossless WebP file move farther", async () => {
    // Discs whose edges have many shades. On the white ground, each one has a color that is no neighbour of another.
    const side = 240, data = Buffer.alloc(3 * side * side, 255), colors = [[200, 40, 30], [30, 90, 200], [20, 140, 60], [90, 30, 120]];
    for (let y = 0; y < side; y++) for (let x = 0; x < side; x++) {
        const at = Math.floor(x / 60) + 4 * Math.floor(y / 60), away = Math.hypot(x % 60 - 29.5 + at / 16, y % 60 - 29.5), part = Math.min(1, Math.max(0, 22.5 + at / 9 - away));
        for (let c = 0; c < 3; c++) data[3 * (side * y + x) + c] = Math.round(255 + part * (colors[at % 4][c] - 255));
    }
    const file = await sharp(data, { raw: { width: side, height: side, channels: 3 } }).png().toBuffer(), sizes = [];
    for (const [options, most] of [[{ lossless: true }, 0], [{ quality: 90 }, 6], [{}, 16]]) {
        const found = Buffer.from((await convert(file, { format: "webp", ...options })).data); assert(found.includes("VP8L"), "it has no losses");
        const levels = await sharp(found).removeAlpha().raw().toBuffer(), far = levels.reduce((all, v, i) => Math.max(all, Math.abs(v - data[i])), 0);
        assert(far <= most && (!most || far > most / 2), `colors move by ${far} levels with ${JSON.stringify(options)}`); sizes.push(found.length);
    }
    assert(sizes[2] < sizes[1] && sizes[1] < sizes[0], `${sizes.join(", ")} bytes`);
});

test("everything else gets a quality that is enough for nearly all pictures", async () => {
    const file = await pixels(200, 150, 20).png().toBuffer();
    assert(same(await convert(file, { format: "png", quality: "auto" }), await convert(file, { format: "png" })));
    assert(same(await convert(movie(), { quality: "auto" }), await convert(movie(), { quality: enough.webp })));
    const small = await pixels(40, 40, 20).png().toBuffer();
    for (const format of ["webp", "avif", "jpeg"])
        assert(same(await convert(small, { format, quality: "auto" }), await convert(small, { format, quality: enough[format] })), "a small picture says too little");
});

const size = [400, 300];
/** An animation with a picture of each of these kinds. A third entry paints a small square over it. */
const film = async (...kinds) => sharp(await Promise.all(kinds.map(([noise, flat, square]) => pixels(...size, noise, flat).composite(square ? [{ input: { create: { width: 60, height: 60, channels: 3, background: "white" } }, left: 80, top: 80 }] : []).png().toBuffer())), { join: { animated: true } }).webp({ lossless: true, delay: kinds.map(() => 90), loop: 0 }).toBuffer();

test("an AVIF animation gets the quality that its first frame needs, and a higher one if a later frame needs that", async () => {
    const kinds = [[12, false], [60, false], [0, true]], own = { format: "avif" }, found = [];
    const quality = async (file, auto) => { for (let q = 55; q <= 73; q++) if (same(auto, await convert(file, { ...own, quality: q }))) return q; };
    for (const kind of kinds) {
        const file = await film(kind, [...kind, true]), auto = await convert(file, { ...own, quality: "auto" });
        assert.equal(auto.frames, 2);
        found.push([await quality(file, auto), kind]);
        assert(found.at(-1)[0], "no quality gives this file");
    }
    found.sort((a, b) => a[0] - b[0]);
    const [low, least] = found[0], [high, most] = found.at(-1);
    assert(low < high, String(found));
    const falls = await film(most, least), rises = await film(least, most);
    assert.equal(await quality(falls, await convert(falls, { ...own, quality: "auto" })), high, "it never gets lower");
    const [auto, below, above] = await Promise.all(["auto", low, high].map(async q => (await convert(rises, { ...own, quality: q })).data.length));
    assert(auto > below && auto !== above, `${below}, ${auto}, ${above}`);
});

test("a WebP animation gets the quality that its first frame needs, and a higher one if a later frame needs that", async () => {
    const kinds = [[12, false], [60, false], [0, true]], own = { format: "webp", lossless: false }, found = [];
    const quality = async (file, auto) => { for (let q = 50; q <= 88; q++) if (same(auto, await convert(file, { ...own, quality: q }))) return q; };
    for (const kind of kinds) {
        const file = await film(kind, [...kind, true]), auto = await convert(file, { ...own, quality: "auto" });
        assert.equal(auto.frames, 2);
        assert(same(auto, await convert(file, own)), "it is the default");
        found.push([await quality(file, auto), kind]);
        assert(found.at(-1)[0], "no quality gives this file");
    }
    found.sort((a, b) => a[0] - b[0]);
    const [low, least] = found[0], [high, most] = found.at(-1);
    assert(low < high, String(found));
    const falls = await film(most, least), rises = await film(least, most);
    assert.equal(await quality(falls, await convert(falls, { ...own, quality: "auto" })), high, "it never gets lower");
    // The first frame of the other one is as with the low quality, and the second one needs about as many bytes as with the high one.
    const [auto, below, above] = await Promise.all(["auto", low, high].map(async q => Buffer.from((await convert(rises, { ...own, quality: q })).data)));
    const first = b => b.subarray(b.indexOf("ANMF"), b.indexOf("ANMF", b.indexOf("ANMF") + 4)), rest = b => b.length - b.indexOf("ANMF", b.indexOf("ANMF") + 4);
    assert(first(auto).equals(first(below)));
    assert(rest(auto) > (rest(below) + 3 * rest(above)) / 4, `${rest(below)}, ${rest(auto)}, ${rest(above)}`);
});

// With a low quality, the first frame of these seemed to need too many bytes without losses, so the file got losses and more bytes.
test("a WebP animation of a drawing has no losses if that takes fewer bytes, also with a low quality", async () => {
    const side = 150;
    for (const seed0 of [2457, 2484, 2550, 2603]) {
        let seed = seed0;
        const next = n => ((seed = Math.imul(seed, 1103515245) + 12345 >>> 0) >>> 16) % n, color = () => [next(256), next(256), next(256)];
        const back = color(), cell = 3 + next(8), inks = Array.from({ length: 2 + next(3) }, color), share = 10 + next(50);
        const tile = Array.from({ length: 16 }, () => next(100) < share ? 1 + next(inks.length) : 0), light = next(3) === 2, data = Buffer.alloc(3 * side * side);
        for (let i = 0; i < data.length; i++) {
            const at = Math.floor(i / 3), x = at % side, y = Math.floor(at / side), ink = tile[Math.floor(y / cell) % 4 * 4 + Math.floor(x / cell) % 4];
            data[i] = (ink ? inks[ink - 1] : back)[i % 3] * (light ? 200 + x / 3 : 256) / 256;
        }
        const one = sharp(data, { raw: { width: side, height: side, channels: 3 } }), other = one.clone().composite([{ input: { create: { width: 8, height: 8, channels: 3, background: "white" } }, left: 20, top: 20 }]);
        const file = await sharp(await Promise.all([one, other].map(p => p.png().toBuffer())), { join: { animated: true } }).webp({ lossless: true, delay: [200, 200] }).toBuffer();
        for (const width of [120, 150]) {
            const [auto, usual] = await Promise.all(["auto", enough.webp].map(async quality => Buffer.from((await convert(file, { width, quality })).data)));
            if (usual.includes("VP8 ")) continue;
            assert(auto.length <= usual.length, `${seed0} at ${width}: ${auto.length} bytes, and ${usual.length} without losses`);
        }
    }
});

test("with effort small, an AVIF file looks as good with a lower quality", async () => {
    for (const [noise, flat] of [[12, false], [60, false], [0, true]]) {
        const file = await pixels(240, 180, noise, flat).png().toBuffer(), found = [];
        // The search for the smallest file makes up for the most. Without the time for it, the other ways do for less.
        for (const options of [{}, { effort: "small" }, { effort: "small", cpuMs: 1 }]) {
            const own = { format: "avif", ...options }, auto = await convert(file, own);
            let quality = 40;
            while (quality <= 80 && !same(auto, await convert(file, { ...own, quality }))) quality++;
            assert(quality <= 80, "no quality gives this file");
            found.push(quality);
        }
        assert(found[1] < found[2] && found[2] <= found[0], `qualities ${found}`);
    }
});

test("quality auto goes with the other options", async () => {
    const source = pixels(300, 200, 9), file = await source.clone().png().toBuffer(), exact = await convert(file, { quality: "auto", lossless: true });
    assert(Buffer.compare(await sharp(Buffer.from(exact.data)).removeAlpha().raw().toBuffer(), await source.clone().raw().toBuffer()) === 0);
    assert((await convert(file, { quality: "auto", effort: "small", width: 150 })).width === 150);
    assert((await optimize(file, { quality: "auto" })).data.length <= file.length);
    for (const quality of ["Auto", "best", "80", ["auto"], ""])
        await assert.rejects(convert(file, { quality }), error => error instanceof KotsubuError && error.code === "INVALID_OPTIONS");
});

test("with format auto, each format gets its own quality", async () => {
    const formats = new Set();
    for (const [noise, flat] of [[0, true], [12, false], [60, false]]) for (const save of ["png", "jpeg"]) {
        const file = await pixels(400, 300, noise, flat)[save]().toBuffer(), all = { quality: "auto", format: "auto" };
        for (const accept of ["image/avif,image/webp,*/*", ["avif"], "image/webp,*/*", "*/*", ["jpeg"], ["png"], undefined]) {
            const found = await convert(file, { ...all, accept }), label = `${noise} ${flat} ${save} ${accept}: ${found.format}`;
            formats.add(found.format);
            // Next to AVIF, only smaller files count, so a WebP file can come from somewhere else than usually.
            const alone = await convert(file, { format: found.format, quality: "auto" });
            assert(same(found, alone) || (String(accept).includes("avif") && found.format === "webp"), label);
        }
        const exact = await convert(file, { ...all, lossless: true, accept: "image/avif,image/webp" }), shown = data => sharp(Buffer.from(data)).removeAlpha().raw().toBuffer();
        assert.equal(exact.format, "webp");
        if (save === "png") assert.equal(Buffer.compare(await shown(exact.data), await shown(file)), 0);
    }
    assert.deepEqual([...formats].sort(), ["avif", "jpeg", "png", "webp"]);
});
