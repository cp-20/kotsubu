// format: "auto", which picks the smallest format that somebody can show
import assert from "node:assert/strict";
import { test } from "node:test";
import sharp from "sharp";
import * as full from "kotsubu";
import { Kotsubu, KotsubuError } from "kotsubu/custom";
import * as lite from "kotsubu/lite";
import readGif from "kotsubu/read/gif";
import readJpeg from "kotsubu/read/jpeg";
import readPng from "kotsubu/read/png";
import writeAvif from "kotsubu/write/avif";
import writeJpeg from "kotsubu/write/jpeg";
import writePng from "kotsubu/write/png";
import writeWebp from "kotsubu/write/webp";
import { movie } from "./inputs.mjs";
import { wide } from "../native/test/wide.mjs";

const { accepted } = full, convert = wide(full.convert), optimize = wide(full.optimize);
const chrome = "image/avif,image/webp,image/apng,image/svg+xml,image/*,*/*;q=0.8", oldSafari = "image/webp,image/png,image/svg+xml,image/*;q=0.8,video/*;q=0.8,*/*;q=0.5";
const only = formats => new Kotsubu({ formats });
const code = wanted => error => error instanceof KotsubuError && error.code === wanted;

let seed = 1;
const random = n => (seed = Math.imul(1664525, seed) + 1013904223 >>> 0) * n / 2 ** 32 | 0;
/** A PNG file with a picture of one kind */
const kinds = {
    noise: () => () => [random(256), random(256), random(256), 255],
    photo: () => { const a = 20 + random(60), b = 30 + random(60); return (x, y) => [128 + 90 * Math.sin(x / a + y / b) + random(12), 110 + 80 * Math.cos(y / a) + random(12), 100 + 60 * Math.sin(x / b) + random(12), 255]; },
    drawing: () => { const step = 8 + random(40), colors = Array.from({ length: 5 }, () => [random(256), random(256), random(256), 255]); return (x, y) => colors[(Math.floor(x / step) * 3 + Math.floor(y / step)) % 5]; },
    shape: () => { const r = 10 + random(90), color = [random(256), random(256), random(256)]; return (x, y) => [...color, Math.max(0, Math.min(255, 128 + 60 * (r - Math.hypot(x - 60, y - 50))))]; },
    gradient: () => { const a = 1 + random(4), b = 1 + random(4); return (x, y) => [(a * x + b * y) / 4 & 255, x / 3 & 255, 90, 255]; },
    lines: () => { const step = 30 + random(30), tone = random(100); return (x, y) => { const v = Math.max(tone, 255 * (Math.abs((x + 400 - y) % step - step / 2) - 0.4)); return [v, v, v, 255]; }; },
};
function picture(kind, width, height) {
    const color = kinds[kind](), data = Buffer.alloc(4 * width * height);
    for (let y = 0; y < height; y++) for (let x = 0; x < width; x++) data.set(color(x, y).map(v => Math.max(0, Math.min(255, Math.round(v)))), 4 * (y * width + x));
    return sharp(data, { raw: { width, height, channels: 4 } }).png().toBuffer();
}
/** The mean difference of two files in front of gray, and whether all visible pixels are the same */
async function apart(a, b) {
    const [p, q] = await Promise.all([a, b].map(file => sharp(file).toColourspace("srgb").ensureAlpha().raw().toBuffer({ resolveWithObject: true })));
    assert.deepEqual([p.info.width, p.info.height], [q.info.width, q.info.height]);
    let sum = 0, same = true;
    for (let i = 0; i < p.data.length; i += 4) for (let c = 0; c < 3; c++) {
        const x = (p.data[i + c] - 128) * p.data[i + 3], y = (q.data[i + c] - 128) * q.data[i + 3];
        sum += Math.abs(x - y) / 255;
        same &&= x === y && p.data[i + 3] === q.data[i + 3];
    }
    return { mean: sum / p.data.length * 4 / 3, same };
}

test("a header names AVIF and WebP, and refuses the common formats", () => {
    const common = ["jpeg", "png", "gif", "svg", "bmp"];
    for (const [accept, wanted] of [
        [chrome, ["avif", "webp", ...common]], [oldSafari, ["webp", ...common]], ["*/*", common], ["image/*", common], ["", common], [",;=q", common],
        ["image/avif;q=0, image/webp;q=0.001", ["webp", ...common]], ["IMAGE/AVIF ; Q=0.5", ["avif", ...common]], ["image/avif;q=0.000", common],
        ["image/jpeg;q=0,image/heic,image/tiff", ["png", "gif", "svg", "bmp", "tiff"]], ["ximage/avif,image/avifx", common],
        [undefined, ["webp", ...common]], [null, ["webp", ...common]], [["webp", "avif", "webp"], ["avif", "webp"]], [[], []],
    ]) assert.deepEqual(accepted(accept), wanted, String(accept));
    for (const accept of [5, {}, ["jpg"], ["image/webp"], [null], true]) assert.throws(() => accepted(accept), code("INVALID_OPTIONS"));
    assert.deepEqual(accepted(accepted(chrome)), accepted(chrome));
});

test("accept is only for auto, and both are checked", async () => {
    const file = await picture("shape", 40, 30);
    for (const options of [{ format: "webp", accept: chrome }, { format: "webp", accept: null }, { accept: ["jpg"] }, { format: "auto", accept: ["jpg"] }, { format: "auto", accept: 1 }, { format: "auto", quality: 0 }])
        for (const call of [convert, optimize]) await assert.rejects(call(file, options), code("INVALID_OPTIONS"));
    await assert.rejects(full.metadata(file, { accept: chrome }), code("INVALID_OPTIONS"));
});

test("with accept, nobody has to ask for the format auto", async () => {
    for (const kind of ["photo", "drawing", "shape"]) {
        const file = await picture(kind, 300, 200);
        for (const accept of [chrome, oldSafari, "*/*", ["avif"], ["jpeg", "png"]]) for (const call of [convert, optimize])
            assert.deepEqual(await call(file, { accept }), await call(file, { format: "auto", quality: "auto", accept }), `${kind} for ${accept}`);
        // A request without this header gets what everybody gets who says nothing.
        for (const accept of [undefined, null]) assert.deepEqual(await convert(file, { accept }), await convert(file), kind);
    }
    assert.deepEqual(await convert(movie(), { accept: null }), await convert(movie()));
});

test("each result has a format that was accepted, looks like its source, and is rarely larger than another one", async () => {
    const formats = {}, bytes = { auto: 0, webp: 0, avif: 0 };
    for (let i = 0; i < 60; i++) {
        const kind = Object.keys(kinds)[i % 5], [w, h] = i < 20 ? [1 + random(130), 1 + random(130)] : [150 + random(350), 150 + random(350)], file = await picture(kind, w, h);
        const options = { quality: 40 + random(59), ...(i % 3 ? {} : { width: 1 + random(w) }), effort: ["balanced", "fast", "small"][random(3)] }, label = `${i} ${kind} ${w} × ${h} ${JSON.stringify(options)}`;
        const source = await convert(file, { ...options, format: "png" }), lossy = await convert(file, { ...options, format: "webp", lossless: false });
        for (const [accept, allowed] of [[chrome, ["avif", "webp"]], [oldSafari, ["webp"]], ["*/*", ["png", "jpeg"]], [["avif"], ["avif"]], [["jpeg"], ["jpeg"]]]) {
            const result = await convert(file, { ...options, format: "auto", accept });
            assert(allowed.includes(result.format), `${label}: ${result.format} for ${accept}`);
            assert.equal(result.contentType, "image/" + result.format);
            assert.equal((await sharp(result.data).metadata()).format, result.format === "avif" ? "heif" : result.format, label);
            if (kind === "shape") assert.notEqual(allowed.length === 2 && result.format, "jpeg", label);
            // JPEG files put transparent pictures on white, and mix the colors of 2 × 2 pixels like WebP. That shows at the edge of a tiny shape.
            const background = async file => result.format === "jpeg" ? sharp(file).flatten({ background: "white" }).png().toBuffer() : file;
            const { mean } = await apart(await background(source.data), result.data), usual = kind === "shape" && result.format === "jpeg" ? 20 : (await apart(source.data, lossy.data)).mean;
            assert(mean < 5 + 1.5 * usual, `${label}: ${result.format} is ${mean} away, and usually ${usual}`);
            if (accept !== chrome) continue;
            formats[result.format] = (formats[result.format] ?? 0) + 1;
            if (kind !== "noise") bytes.auto += result.data.length;
        }
        // The same look takes AVIF more bytes for pure noise, which no real picture has.
        if (kind === "noise") continue;
        bytes.webp += (await convert(file, { ...options, format: "webp" })).data.length;
        bytes.avif += (await convert(file, { ...options, format: "auto", accept: ["avif"] })).data.length;
    }
    assert(formats.avif >= 10 && formats.webp >= 10, JSON.stringify(formats));
    assert(bytes.auto < 1.05 * Math.min(bytes.webp, bytes.avif), JSON.stringify(bytes));
});

/** With more time than usual, there are an AVIF file and one without losses where that could be good enough. It looks better, so it wins with up to a fifth more bytes. */
async function rightOfBoth(file, options, label) {
    const all = await convert(file, { ...options, accept: chrome, cpuMs: Infinity }), avif = await convert(file, { ...options, accept: ["avif"], cpuMs: Infinity });
    const exact = await convert(file, { width: options.width, format: "webp", lossless: true, cpuMs: Infinity }), most = 1.2 * avif.data.length;
    // With lossless: true, a small file has up to 14 other bytes, also next to one for format: "webp". And there can be one with fewer colors, which is smaller.
    const said = `${label} ${JSON.stringify(options)}: ${all.format} with ${all.data.length} bytes, AVIF ${avif.data.length}, WebP ${exact.data.length}`;
    if (all.format === "webp") assert(all.data.length <= Math.min(most, exact.data.length + 20), said);
    else assert(all.data.length === avif.data.length && exact.data.length + 20 > most, said);
    return { all, least: Math.min(avif.data.length, exact.data.length), said };
}

test("without a limit for the time, a file without losses wins with up to a fifth more bytes, or else the AVIF file", async () => {
    // Not for "gradient": rows that repeat at a slant take 200 bytes without losses, but the guess expects thousands, so nobody makes that file.
    let smaller = 0;
    for (let i = 0; i < 30; i++) {
        const kind = ["drawing", "shape"][i % 2], file = await picture(kind, 150 + random(350), 150 + random(350)), options = { quality: i % 4 < 2 ? "auto" : 50 + random(45) };
        const usual = await convert(file, { ...options, accept: chrome }), { all, least, said } = await rightOfBoth(file, options, `${i} ${kind}`);
        assert(usual.data.length <= 1.3 * least || usual.format === "webp", `${said}, usually ${usual.data.length}`);
        smaller += all.data.length < usual.data.length;
    }
    assert(smaller, "more time never helps");
});

// The guess for a file without losses is up to eight times too large for such pictures. An AVIF file with effort "small" is short enough to seem better then.
test("with effort small, thin slanted lines stay without losses", async () => {
    for (let i = 0; i < 12; i++) {
        const { all, said } = await rightOfBoth(await picture("lines", 200 + random(120), 200 + random(120)), { effort: "small" }, `${i} lines`);
        assert.equal(all.format, "webp", said);
    }
});

test("with effort small, a large picture with a few rectangles stays without losses", async () => {
    for (let i = 0; i < 16; i++) {
        const rectangles = Array.from({ length: 4 }, () => `<rect x="${random(20)}" y="${random(20)}" width="${2 + random(12)}" height="${2 + random(12)}"/>`);
        const file = new TextEncoder().encode(`<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 24 24" fill="#e33"><rect width="24" height="24" fill="#eee"/>${rectangles.join("")}</svg>`);
        const { all, said } = await rightOfBoth(file, { effort: "small", width: 1000 }, `${i} ${rectangles.join("")}`);
        assert.equal(all.format, "webp", said);
    }
});

test("exact pixels stay exact in the smallest format that can keep them", async () => {
    for (const kind of Object.keys(kinds)) {
        const file = await picture(kind, 90 + random(100), 90 + random(100));
        for (const options of [{ quality: 100 }, { lossless: true, quality: 50 }]) for (const [accept, format] of [[chrome, "webp"], ["*/*", "png"], [["avif", "jpeg"], "avif"]]) {
            const result = await convert(file, { ...options, format: "auto", accept });
            assert.equal(result.format, format);
            assert((await apart(file, result.data)).same, `${kind} as ${format}`);
        }
        await assert.rejects(convert(file, { format: "auto", accept: ["jpeg"], lossless: true }), code("INVALID_OPTIONS"));
    }
});

/** A WebP file with these frames. `clear` ones have a transparent corner. */
async function film(width, height, frames, clear = () => false) {
    const pictures = await Promise.all(Array.from({ length: frames }, (_, i) => {
        const data = Buffer.alloc(4 * width * height);
        for (let y = 0; y < height; y++) for (let x = 0; x < width; x++)
            data.set([128 + 90 * Math.sin((x + 3 * i) / 31 + y / 47), 110 + 80 * Math.cos(y / 29), 100 + 60 * Math.sin(x / 40), clear(i) && x + y < 40 ? 0 : 255], 4 * (y * width + x));
        return sharp(data, { raw: { width, height, channels: 4 } }).png({ compressionLevel: 1 }).toBuffer();
    }));
    return sharp(pictures, { join: { animated: true } }).webp({ lossless: true, effort: 0, delay: pictures.map(() => 60), loop: 0 }).toBuffer();
}

test("an opaque animation becomes AVIF where that can be shown, and a transparent one WebP", async () => {
    const auto = { format: "auto", quality: "auto" };
    async function becomes(file, format, options, label) {
        const found = await convert(file, { ...auto, ...options }), { accept, ...rest } = options;
        assert.equal(found.format, format, label);
        assert.deepEqual(found, await convert(file, { quality: "auto", ...rest, format }), label);
    }
    const opaque = await film(320, 240, 12);
    for (const [accept, format] of [[chrome, "avif"], [["avif", "png"], "avif"], [oldSafari, "webp"], [undefined, "webp"], ["*/*", "png"]])
        await becomes(opaque, format, { accept }, String(accept));
    await becomes(opaque, "webp", { accept: chrome, quality: 100 }, "exact pixels");
    // Safari doesn't know which pixels of an AVIF animation are transparent. That can begin with any frame.
    for (const first of [0, 5, 11]) {
        const file = await film(320, 240, 12, i => i >= first);
        await becomes(file, "webp", { accept: chrome }, `transparent from frame ${first}`);
        await becomes(file, "png", { accept: ["avif", "png"] }, `transparent from frame ${first}, without WebP`);
        await becomes(file, "avif", { accept: ["avif"] }, `transparent from frame ${first}, only AVIF`);
    }
});

test("an animation stays WebP if AVIF would be larger, too slow or too large to write", async () => {
    const format = async (file, options) => (await convert(file, { format: "auto", quality: "auto", accept: chrome, ...options })).format;
    assert.equal(await format(await film(40, 40, 6)), "webp", "few pixels");
    // By our estimate, these 400,000 pixels take less than 5 ms as WebP on a fast server, and more as AVIF.
    const { data: soon } = await convert(await film(200, 200, 10), { quality: 60 });
    assert(soon.length < 50_000, String(soon.length));
    assert.equal(await format(soon), "webp");
    assert.equal(await format(soon, { effort: "small" }), "avif", "effort small doesn't look at the time");
    // A frame with more than 2,400,000 pixels doesn't fit next to the AVIF writer.
    const large = await film(1600, 1510, 2);
    await assert.rejects(convert(large, { format: "avif" }), code("LIMIT_EXCEEDED"));
    assert.equal(await format(large), "webp");
    assert.equal(await format(large, { width: 1500 }), "avif");
    // The limit is lower for an animation that is an AVIF file already.
    const from = await convert(await film(800, 640, 2), { format: "avif" });
    await assert.rejects(convert(from.data, { format: "avif" }), code("LIMIT_EXCEEDED"));
    assert.equal(await format(from.data), "webp");
});

test("a long animation stays WebP, unless there is more time", async () => {
    const format = async (file, cpuMs) => (await convert(file, { format: "auto", accept: chrome, cpuMs })).format;
    // Both take too long in either format, so the smaller file wins. But 20 times 1024 × 1024 pixels are more than 2^24. Twice the time is
    // enough for twice as many.
    const few = await film(1024, 1024, 15), many = await film(1024, 1024, 20);
    assert.deepEqual([await format(few), await format(many)], ["avif", "webp"]);
    assert.deepEqual([await format(many, 11), await format(many, 20), await format(many, Infinity)], ["webp", "avif", "avif"]);
    // With less than the usual time, the limits stay.
    assert.equal(await format(few, 1), "avif");
});

test("a tiny animation becomes WebP, or else what is left", async () => {
    const file = movie();
    for (const [accept, format] of [[chrome, "webp"], [undefined, "webp"], ["*/*", "png"], [["jpeg", "png"], "png"], [["avif", "jpeg"], "avif"]]) {
        const result = await convert(file, { format: "auto", accept });
        assert.deepEqual([result.format, result.frames], [format, 3], String(accept));
    }
    await assert.rejects(convert(file, { format: "auto", accept: ["jpeg"] }), code("UNSUPPORTED_CONVERSION"));
});

test("optimize only returns an original that was accepted", async () => {
    const file = await picture("drawing", 60, 50), webp = Buffer.from((await convert(file, { quality: 100 })).data), limits = { quality: 100 };
    const svg = `<svg xmlns="http://www.w3.org/2000/svg" width="700" height="700"><circle cx="350" cy="350" r="300" fill="#c84"/></svg>`;
    assert.equal((await optimize(webp, { ...limits, format: "auto", accept: chrome })).action, "original");
    assert.equal((await optimize(webp, { ...limits, format: "auto", accept: "*/*" })).format, "png");
    assert.equal((await optimize(Buffer.from(svg), { format: "auto", accept: chrome })).format, "svg");
    assert.notEqual((await optimize(Buffer.from(svg), { format: "auto", accept: ["avif", "webp"] })).format, "svg");
    // Too large to convert, so there is only the original, if somebody can show it.
    const large = await sharp({ create: { width: 4000, height: 4000, channels: 3, background: "red" } }).webp({ lossless: true }).toBuffer();
    assert.equal((await optimize(large, { format: "auto", accept: chrome })).action, "original");
    await assert.rejects(optimize(large, { format: "auto", accept: "*/*" }), code("LIMIT_EXCEEDED"));
});

test("only formats with a writer come out, and the usual one if none of them is accepted", async () => {
    const file = await picture("photo", 200, 150), some = parts => only([readPng, readJpeg, readGif, ...parts]);
    for (const [parts, accept, format] of [
        [[writeWebp, writeJpeg], chrome, "webp"], [[writeWebp], "*/*", "webp"], [[writeAvif], "*/*", "avif"], [[writeAvif, writeJpeg], chrome, "avif"],
        [[writeJpeg, writePng], chrome, "jpeg"], [[writePng], chrome, "png"], [[writeAvif, writeJpeg], ["webp"], "avif"],
    ]) assert.equal((await some(parts).convert(file, { format: "auto", accept })).format, format);
    assert.equal((await lite.convert(file, { format: "auto", accept: chrome })).format, "webp");
    await assert.rejects(some([]).convert(file, { format: "auto" }), code("UNSUPPORTED_FORMAT"));
    // Transparent pictures are PNG files next to JPEG, and drawings the smaller one of both, also without the writer for WebP.
    for (const kind of ["shape", "drawing"]) {
        const file = await picture(kind, 200, 150), sizes = await Promise.all(["png", "jpeg"].map(async format => (await convert(file, { format, quality: 86 })).data.length));
        const { format, data } = await some([writeJpeg, writePng]).convert(file, { format: "auto" });
        if (kind === "shape") assert.equal(format, "png");
        else assert.equal(data.length, Math.min(...sizes));
    }
});

test("a picture that would take too long as AVIF becomes WebP, unless the effort is higher", async () => {
    // By our estimate, this result takes 3.5 ms as WebP on a fast server, and 5.4 as AVIF.
    const source = await sharp(await picture("photo", 640, 480)).jpeg({ quality: 60 }).toBuffer(), call = effort => full.convert(source, { width: 460, quality: 80, format: "auto", accept: chrome, effort });
    for (const effort of [undefined, "fast"]) assert.equal((await call(effort)).format, "webp");
    for (const effort of ["balanced", "small"]) assert.equal((await call(effort)).format, "avif");
});

test("the time for the C functions says how long a conversion should take, and never makes one fail", async () => {
    const source = await sharp(await picture("photo", 640, 480)).jpeg({ quality: 60 }).toBuffer(), drawn = '<svg xmlns="http://www.w3.org/2000/svg" width="900" height="900"><radialGradient id="a"><stop stop-color="#fe8"/><stop offset="1" stop-color="#137"/></radialGradient><circle cx="450" cy="450" r="400" fill="url(#a)"/></svg>';
    const { data: recording } = await convert(await film(200, 200, 10), { quality: 60 });
    const all = { photo: [source, { width: 460, quality: 80 }], drawing: [Buffer.from(drawn), {}], recording: [recording, {}] };
    const times = [0.001, 1, 5, 9.9, 10, 10.1, 15, 20, 50, 1e9, Infinity];
    for (const [name, [file, options]] of Object.entries(all)) {
        const call = more => convert(file, { ...options, accept: chrome, ...more }), usual = await call(), free = await call({ cpuMs: Infinity });
        // The usual time is 10 ms.
        assert.deepEqual((await call({ cpuMs: 10 })).data, usual.data);
        // With "small", there is no limit, but a number counts.
        assert.equal((await call({ effort: "small" })).format, free.format);
        assert.equal((await call({ effort: "small", cpuMs: 10 })).format, usual.format);
        const formats = [];
        for (const cpuMs of times) {
            const result = await call({ cpuMs });
            formats.push(result.format);
            assert.deepEqual((await call({ cpuMs })).data, result.data);
        }
        const first = formats.indexOf("webp"), last = formats.lastIndexOf("webp");
        // AVIF needs more time than WebP. If there is too little for both, the smaller file is better.
        assert(!formats.slice(first, last).includes("avif"), name + ": " + formats);
        assert.equal(formats.at(-1), "avif", name);
        if (name === "photo") assert.deepEqual([usual.format, formats[7]], ["webp", "avif"]);
    }
});
