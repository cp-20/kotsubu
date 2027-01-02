// GIF files that are converted while they come: the results have the same bytes as from the whole file, however it comes
import assert from "node:assert/strict";
import { test } from "node:test";
import { convert as convertGiven } from "kotsubu";
import readGif from "../dist/parts/node/read-gif.mjs";
import { wide } from "../native/test/wide.mjs";
const convert = wide(convertGiven);

const word = n => [n & 255, n >> 8];
/** The indices as LZW data that never repeats anything: nine bits for each one */
function lzw(indices) {
    const codes = Math.ceil(indices.length / 250) + indices.length + 1, out = Buffer.alloc(Math.ceil(codes * 9 / 8));
    let at = 0;
    const put = code => { out[at >> 3] |= code << (at & 7); out[(at >> 3) + 1] |= code >> 8 - (at & 7); at += 9; };
    indices.forEach((index, i) => { if (i % 250 === 0) put(256); put(index); });
    put(257);
    const blocks = [Buffer.of(8)];
    for (let i = 0; i < out.length; i += 255) blocks.push(Buffer.of(Math.min(255, out.length - i)), out.subarray(i, i + 255));
    return Buffer.concat([...blocks, Buffer.of(0)]);
}
const palette = (shift = 0) => Buffer.from(Array.from({ length: 256 }, (_, i) => [i, (i * 3 + shift) & 255, 255 - i]).flat());
/** Each frame: its place, `index(x, y)`, and what else the file says about it */
function gif(w, h, frames, { plays, end = [0x3b], colors = palette() } = {}) {
    const parts = [Buffer.from("GIF89a"), Buffer.from([...word(w), ...word(h), 0xf7, 0, 0]), colors];
    if (plays !== undefined) parts.push(Buffer.from([0x21, 0xff, 11, ...Buffer.from("NETSCAPE2.0"), 3, 1, ...word(plays), 0]));
    for (const { x = 0, y = 0, width = w, height = h, index, clear, stays = 1, own, ms = 40 } of frames) {
        parts.push(Buffer.from([0x21, 0xf9, 4, stays << 2 | (clear === undefined ? 0 : 1), ...word(ms / 10), clear ?? 0, 0, 0x2c, ...word(x), ...word(y), ...word(width), ...word(height), own ? 0x87 : 0]));
        if (own) parts.push(own);
        parts.push(lzw(Uint8Array.from({ length: width * height }, (_, i) => index(i % width, Math.floor(i / width)))));
    }
    return new Uint8Array(Buffer.concat([...parts, Buffer.from(end)]));
}
const some = (n, frame) => Array.from({ length: n }, (_, i) => frame(i)), waves = i => ({ index: (x, y) => (x * y >> 4) + (x + i * 5 >> 3) * 7 & 255 });
// The writer needs more pixels than this for an AVIF file.
const w = 240, h = 180, last = (n, more, usual = waves) => some(n, i => i === n - 1 || i === n - 3 ? { ...usual(i), ...more(i) } : usual(i));
const files = {
    opaque: gif(w, h, some(26, waves), { plays: 3 }),
    "a late frame with its own colors": gif(w, h, last(26, () => ({ own: palette(90) }))),
    "early frames with their own colors": gif(w, h, some(26, i => ({ ...waves(i), own: i > 1 ? palette(i * 9) : undefined }))),
    "transparent from the start": gif(w, h, some(26, i => ({ ...waves(i), clear: 9, stays: 2 }))),
    "holes at the end": gif(w, h, [...some(24, waves), { ...waves(1), stays: 2 }, { ...waves(2), clear: 7 }]),
    "a place is cleared at the end": gif(w, h, [...some(24, waves), { ...waves(1), stays: 2 }, { ...waves(2), x: 50, y: 40, width: 100, height: 90 }, waves(3)], { plays: 0 }),
    "earlier pixels come back": gif(w, h, some(26, i => ({ ...waves(i), ...i ? { x: 20, width: 210, stays: i % 2 ? 3 : 1 } : {} }))),
    "few colors": gif(w, h, some(26, i => ({ index: (x, y) => (x >> 5) + (y + i * 4 >> 4) & 15 })), { colors: Buffer.concat([palette().subarray(0, 48), Buffer.alloc(720)]) }),
    "more frames than an AVIF file gets": gif(60, 50, some(1100, i => ({ index: (x, y) => i + x & 255, ...i ? { width: 30, height: 30 } : {} }))),
    "few pixels": gif(1000, 900, some(2, waves)),
    "bytes behind the end": gif(w, h, some(26, waves), { end: [0x3b, ...Array(70000).fill(0x2c)] }),
    "a frame for no time": gif(w, h, some(26, i => ({ ...waves(i >> 1), ms: i % 2 * 50 }))),
};
const other = {
    "one frame": gif(1200, 900, some(1, waves)),
    "no end": gif(w, h, some(26, waves), { end: [] }),
    "a cut frame": files.opaque.subarray(0, files.opaque.length - 9000),
    "a frame outside": gif(w, h, last(26, () => ({ x: 100 }))),
    "too many frames": gif(64, 64, some(2001, i => ({ index: () => i & 255, ...i ? { width: 24, height: 20 } : {} }))),
};
const auto = { accept: "image/avif,image/webp", format: "auto" };
const options = [{ format: "webp", width: 120 }, { ...auto, width: 120 }, { format: "webp" }, { ...auto }, { format: "avif", width: 100 }, { format: "png", width: 64 }, { format: "webp", lossless: true, width: 90 },
    { format: "webp", width: 90, height: 90, fit: "cover" }, { format: "webp", colors: "simple", width: 100 }, { ...auto, effort: "small", width: 100 }, { ...auto, cpuMs: Infinity, width: 30 }, { ...auto, effort: "small", cpuMs: Infinity, width: 60 }, { ...auto, cpuMs: 300, width: 100 },
    { accept: "image/avif,image/png", format: "auto", width: 100 }, { format: "webp", quality: 95, width: 100 }, { format: "jpeg", width: 50 }];

let seed = 5;
const random = () => (seed = seed * 1103515245 + 12345 & 0x7fffffff) / 0x7fffffff;
/** A stream with pieces of any size, which takes a break now and then. With `breaks`, it fails there. */
const coming = (bytes, most, breaks = Infinity) => {
    let at = 0;
    return new ReadableStream({
        async pull(c) {
            if (random() < .2) await new Promise(setImmediate);
            if (at >= breaks) return c.error(new Error("transport"));
            if (at >= bytes.length) return c.close();
            c.enqueue(bytes.slice(at, at += 1 + Math.floor(random() * most)));
        },
    }, { highWaterMark: 0 });
};
const outcome = work => work.then(({ data, ...rest }) => ({ ...rest, data: Buffer.from(data).toString("base64") }), ({ code, message }) => ({ code, message }));

// What somebody says about the size, and how each one ended: with a result, or with the usual way
let told = 0;
const ends = [], step = readGif.arrives, { start } = step;
step.start = (found, p) => {
    const machine = start(found, p, { size: told }), take = machine.take;
    return { ...machine, take: (...bytes) => { const result = take(...bytes); if (result) ends.push(result.again ? "again" : "done"); return result; } };
};

for (const [name, file] of Object.entries({ ...files, ...other })) test(`${name}: the same bytes as from the whole file`, async () => {
    assert(file.length > 1 << 20, `${file.length} bytes are too few.`);
    for (const o of options) {
        const expected = await outcome(convert(file, o)), what = JSON.stringify(o);
        for (const [most, size] of [[3000, file.length], [200000, file.length], [200000, 0], [2e6, 0], [90000, 2 * file.length], [90000, 5]]) {
            ends.length = 0;
            told = size;
            assert.deepEqual(await outcome(convert(coming(file, most), o)), expected, `${what}, ${most}, ${size}`);
            // Nobody writes an animated JPEG file.
            if (o.format === "jpeg") assert.deepEqual(ends, []);
            // With a wrong size, the guess about the format can be wrong, too.
            else if (!files[name] || size === 0 || size === file.length) assert.deepEqual(ends, [files[name] ? "done" : "again"], `${what}, ${most}, ${size}`);
        }
    }
});

test("a stream that breaks leaves nothing behind", async () => {
    const o = { ...auto, width: 120 }, expected = await outcome(convert(files.opaque, o));
    for (const share of [.1, .4, .6, .99]) {
        await assert.rejects(convert(coming(files.opaque, 50000, share * files.opaque.length), o), /transport/);
        assert.deepEqual(await outcome(convert(coming(files.opaque, 50000), o)), expected);
    }
});

test("several that come at the same time don't mix", async () => {
    const all = Object.values(files).slice(0, 5), o = { ...auto, width: 80 }, expected = [];
    for (const file of all) expected.push(await outcome(convert(file, o)));
    assert.deepEqual(await Promise.all(all.map(file => outcome(convert(coming(file, 30000), o)))), expected);
});
