// Convert small pictures of all sizes, with a version of the common module
// that stops at a wrong access or at undefined behavior. See compact.sh.
//
//   node module.mjs RASTER_MJS [LARGEST_SIDE]
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { animation, belowAvif, convert, convertSvg, DRAW } from "../../src/engine/core.mjs";
import { room } from "../../src/engine/options.mjs";
import { automatic, longAvif } from "../../test/automatic.mjs";
import { animated, apngOf, chunk, flat, png } from "../../test/inputs.mjs";
import { chance, forEachFrame, pixels as colorsOf } from "./readers/sources.mjs";

const [file, most = 20] = process.argv.slice(2);
const { default: create } = await import(pathToFileURL(file));
const wasm = new WebAssembly.Module(readFileSync(file.replace(/mjs$/, "wasm")));
let report = [], started = 0;
const v = await create({
    instantiateWasm(imports, receive) {
        const instance = new WebAssembly.Instance(wasm, imports);
        receive(instance, wasm);
        return instance.exports;
    },
    // The plans for the memory count what is there when a still picture is complete. So this happens at most once.
    onWriting: () => started++,
    print: line => report.push(line),
    printErr: line => report.push(line),
});

let count = 0;
function run(name, work) {
    count++;
    try {
        report = [];
        started = 0;
        const result = work();
        assert.equal(result.status ?? 0, 0);
        assert.deepEqual(report, []);
        assert(started <= 1, `writing starts ${started} times`);
        return result;
    } catch (error) {
        console.error([name, ...report.slice(0, 40), error.stack].join("\n"));
        process.exit(1);
    }
}

/* ---- Stills ---- */

const all = { width: 0, height: 0 }, FAST = 1 << 4, SMALL = 2 << 4;
// The third one says whether to use as little memory as possible, and the fourth one has the options of native/options.h.
const targets = [["webp", 60], ["webp", 90], ["webp", 100], ["webp", 90, true], ["webp", 100, true],
    ["jpeg", 60], ["jpeg", 95], ["baseline-jpeg", 75], ["png", 90],
    ["png", 90, false, FAST], ["png", 90, false, SMALL]];
const readers = { interlaced: "png", jpeg: "jpeg", progressive: "jpeg", rare: "jpeg", gif: "gif", webp: "webp",
    tiff: "tiff", tiffJpeg: "tiff", tiffWebp: "tiff" };
for (let w = 1; w <= most; w++) for (let h = 1; h <= most; h++) {
    for (const noise of [false, true]) for (const [format, quality, careful, ways] of targets) {
        const name = `${w} × ${h}, noise: ${noise}, to ${format} ${quality}, careful: ${!!careful}, ways: ${ways}`;
        const out = run(name, () => convert(v, png(w, h, noise), "png", { ...all, format, quality, careful, ways }));
        const again = run(name + ", read it", () => convert(v, out.data, out.kind, { ...all, format: "png", quality: 90 }));
        assert.deepEqual([out.width, out.height, again.width, again.height], [w, h, w, h], name);
    }
    for (const [name, kind] of Object.entries(readers)) {
        const p = { width: 1 + h % w, height: 0, format: "webp", quality: 90 };
        run(`${name}, ${w} × ${h} to ${p.width}`, () => convert(v, flat[name](w, h), kind, p));
    }
}

/* ---- Format and quality "auto" ---- */

// What comes out has to be one of the formats, with the right size, and with the exact pixels if somebody wants them. Pictures with
// up to 8,192 pixels become WebP files at once, so there are many larger ones.
const random = chance(1);
let shorter = 0, tried = 0;
for (let i = 0; i < 1500; i++) {
    const { some, one } = random, side = () => 1 + some(2 ** one([3, 5, 7, 8, 8, 9, 9])), w = side(), h = side(), { asked, still } = automatic(random), about = `automatic ${i}, ${w} × ${h}, ${JSON.stringify(asked)}`;
    const raw = colorsOf(random, w, h), size = { width: w, height: h }, p = { ...still, width: some(2) && 1 + some(w), height: 0, careful: +!some(4) };
    const exact = run(about + ", the source", () => convert(v, raw, "rgba", { ...all, format: "png", quality: 90 }, size)), kind = one(["rgba", "png", "webp", "jpeg"]);
    const file = kind === "rgba" ? raw : kind === "png" ? exact.data : run(about + ", the source", () => convert(v, raw, "rgba", { ...all, format: kind, quality: kind === "webp" ? 100 : 80 }, size)).data;
    const out = run(about, () => convert(v, file, kind, p, kind === "rgba" ? size : undefined)), own = { auto: ["webp", "rgba"], simple: ["png", "jpeg"], avif: ["rgba"] }[p.format] ?? [p.format];
    assert(own.includes(out.kind), `${about}: ${out.kind}`);
    assert.deepEqual([out.originalWidth, out.originalHeight, p.width ? out.width : w], [w, h, out.width], about);
    if (p.quality === 100 && asked.lossless !== false && !p.width && kind !== "jpeg" && out.kind !== "jpeg") {
        const again = out.kind === "rgba" ? out.data : run(about + ", read it", () => convert(v, out.data, out.kind, { ...all, format: "rgba", quality: 90 })).data;
        // Colors that nobody can see may change.
        for (let k = 0; k < raw.length; k += 4) if (raw[k + 3] && Buffer.compare(raw.subarray(k, k + 4), again.subarray(k, k + 4))) assert.fail(`${about}: pixel ${k / 4} differs`);
    }
    const avif = longAvif(random, p, out);
    if (!avif) continue;
    tried++;
    const below = run(`${about}, after an AVIF file with ${avif} bytes`, () => belowAvif(v, out, p, avif));
    // DEARER in webp-choice.h: only bytes count if there is more time than usual.
    assert(below.data.length <= (room(p.ways) > 1 ? 1 : 1.25) * avif, about);
    if (!below.data.length) continue;
    assert.deepEqual([below.kind, below.width, below.height], ["webp", out.width, out.height], about);
    // At most with fewer colors
    const again = run(about + ", read it", () => convert(v, below.data, "webp", { ...all, format: "rgba", quality: 90 })).data;
    const wrong = again.reduce((sum, value, k) => sum + (out.data[k | 3] ? Math.abs(value - out.data[k]) : 0), 0) / again.length;
    assert(wrong <= 8, `${about}: the WebP file differs by ${wrong}`);
    shorter++;
}
assert(shorter > 9, `Only ${shorter} of ${tried} WebP files are shorter, so this says little.`);
// Drawings as SVG files take another way.
for (let i = 0; i < 200; i++) {
    const { asked, still } = automatic(random), w = 1 + random.some(300), h = 1 + random.some(300), about = `automatic drawing ${i}, ${w} × ${h}, ${JSON.stringify(asked)}`;
    const text = `<svg xmlns="http://www.w3.org/2000/svg" width="${w}" height="${h}">${random.some(2) ? '<rect width="100%" height="100%" fill="#fe9"/>' : ""}<circle cx="${w / 2}" cy="${h / 3}" r="${h / 4}" fill="#${random.some(4096).toString(16).padStart(3, "0")}"/></svg>`;
    const out = run(about, () => convertSvg(v, new TextEncoder().encode(text), { ...still, ...all }, DRAW)), avif = longAvif(random, still, out);
    assert.deepEqual([out.width, out.height], [w, h], about);
    if (avif) run(about + ", after an AVIF file", () => belowAvif(v, out, { ...still, ...all }, avif));
}

/* ---- Animations ---- */

// Smooth in one direction, except for a square with other pixels
function picture(w, h, direction, square = 0) {
    const data = new Uint8Array(4 * w * h);
    for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
        const value = direction ? 255 * y / h : 255 * x / w, other = x < square && y < square;
        data.set(other ? [x * 199, y * 121, x * y * 57, 255] : [value, 255 - value, 128, 255], 4 * (y * w + x));
    }
    return data;
}

function read(data, w, h, frames) {
    const at = v._malloc(48 + data.length), result = [];
    v.HEAPU8.set(data, at + 48);
    const handle = v._movie_open(at + 48, data.length, 0, 0, at, 80);
    assert(handle);
    assert.deepEqual([...v.HEAPU32.subarray(at >>> 2, (at >>> 2) + 3)], [w, h, frames]);
    for (let i = 0; i < frames; i++) {
        const start = v._movie_next(handle, i, at + 16);
        assert(start);
        result.push({ data: v.HEAPU8.slice(start, start + 4 * w * h), ms: v.HEAPU32[(at >>> 2) + 4] });
    }
    v._movie_close(handle);
    v._free(at);
    return result;
}

// The largest ones are not queued. One of them needs all the memory for symbols.
for (const [w, h] of [[1, 1], [2, 3], [7, 5], [16, 16], [17, 33], [64, 48], [200, 150], [900, 600]]) {
    const [a, b] = [0, 1].map(direction => picture(w, h, direction));
    // With pauses, repeated pictures and small changes
    const pictures = [a, a, b, a, picture(w, h, 0, 9), b, b, picture(w, h, 1, 40), a, ...Array(12).fill([b, a]).flat()];
    const frames = w * h > 1e5 ? pictures.slice(0, 9) : pictures;
    for (const quality of [60, 90, 100]) for (const careful of [false, true]) {
        const name = `${frames.length} frames of ${w} × ${h}, quality ${quality}, careful: ${careful}`;
        let next = 0;
        const reader = { width: w, height: h, frames: frames.length, loops: 3, next: () => ({ data: frames[next], ms: 20 + next++ }) };
        const out = run(name, () => animation(v, reader, { ...all, format: "webp", quality, careful }));
        // Lossy frames have less resolution for colors.
        const difference = quality === 100 ? 0 : w * h < 1000 ? 255 : 30;
        // Some of these frames only make the one before longer.
        const made = read(out.data, w, h, out.frames), times = frames.map((_, i) => 20 + i);
        const shown = forEachFrame({ screens: made.map(({ data }) => data), times: made.map(({ ms }) => ms) }, times);
        assert.deepEqual(shown.times, times, name);
        shown.screens.forEach((data, i) => {
            const wrong = data.reduce((sum, value, k) => sum + Math.abs(value - frames[i][k]), 0) / data.length;
            assert(wrong <= difference, `${name}: frame ${i} differs by ${wrong}`);
        });
    }
}

let seed = 1;
function some(n) {
    seed = (Math.imul(1664525, seed) + 1013904223) >>> 0;
    return Math.floor(seed / 2 ** 32 * n);
}

// WebP animations with one frame, which can be smaller than the canvas
for (let i = 0; i < 100; i++) {
    const part = some(3), w = 1 + some(40), h = 1 + some(40), [x, y] = [part * some(9), part * some(9)].map(n => 2 * n);
    const width = x + w + part * some(20), height = y + h + part * some(20);
    const colors = picture(w, h, some(2), some(30)), expected = new Uint8Array(4 * width * height);
    for (let row = 0; row < h; row++) expected.set(colors.subarray(4 * row * w, 4 * (row + 1) * w), 4 * ((row + y) * width + x));
    const name = `WebP with one frame of ${w} × ${h} on ${width} × ${height}`;
    const still = run(name, () => convert(v, colors, "rgba", { ...all, format: "webp", quality: 100 }, { width: w, height: h }));
    const file = animated(w, h, [Buffer.from(still.data)], 50, [width, height], [x, y]);
    const out = run(name, () => convert(v, file, "webp", { ...all, format: "rgba", quality: 90 }));
    assert.deepEqual([out.width, out.height], [width, height], name);
    assert.deepEqual(new Uint8Array(out.data), expected, name);
    run(name + ", smaller", () => convert(v, file, "webp", { ...all, width: 1 + some(width), format: "png", quality: 90 }));
}

// Animated PNG files with all kinds of pixels, drawn as the specification says
const kinds = [[0, [1, 2, 4, 8, 16]], [2, [8, 16]], [3, [1, 2, 4, 8]], [4, [8, 16]], [6, [8, 16]]];

// The first column, the first row and the steps of each pass
const passes = [[[0, 0, 1, 1]], [[0, 0, 8, 8], [4, 0, 8, 8], [0, 4, 4, 8], [2, 0, 4, 4], [0, 2, 2, 4], [1, 0, 2, 2], [0, 1, 1, 2]]];

// Rows with a filter and the samples of each pixel, and the RGBA values which these are
function pixels(w, h, { type, depth, table, interlaced }) {
    const samples = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 }[type], most = 2 ** depth - 1;
    const level = value => Math.round(value * 255 / most);
    const colors = new Uint8Array(4 * w * h), rows = [];
    for (const [left, top, right, down] of passes[interlaced]) for (let y = top; y < h; y += down) {
        const across = Math.ceil((w - left) / right);
        if (across <= 0) break;
        const row = Buffer.alloc(1 + Math.ceil(across * samples * depth / 8));
        for (let k = 0; k < across; k++) {
            const v = Array.from({ length: samples }, () => some(4) ? some(type === 3 ? table.length : most + 1) : some(2) * (type === 3 ? 0 : most));
            v.forEach((value, i) => {
                const bit = (k * samples + i) * depth;
                if (depth === 16) row.writeUInt16BE(value, 1 + bit / 8);
                else row[1 + (bit >> 3)] |= value << 8 - depth - bit % 8;
            });
            const color = type === 3 ? table[v[0]] : type & 2 ? v.slice(0, 3).map(level) : Array(3).fill(level(v[0]));
            colors.set(type === 3 ? color : [...color, type & 4 ? level(v.at(-1)) : 255], 4 * (y * w + left + k * right));
        }
        rows.push(row);
    }
    return { rows: Buffer.concat(rows), colors };
}

function over(top, below) {
    const [a, b] = [top[3], below[3]], rest = b * (255 - a), sum = a * 255 + rest;
    if (!a) return below;
    return [0, 1, 2].map(i => Math.floor((2 * (top[i] * a * 255 + below[i] * rest) + sum) / (2 * sum))).concat(Math.floor(sum / 255 + 0.5));
}

for (let i = 0; i < 600; i++) {
    const [type, depths] = kinds[some(5)], depth = depths[some(depths.length)];
    const w = 1 + some(some(9) ? 40 : 300), h = 1 + some(40);
    const table = Array.from({ length: 1 + some(Math.min(2 ** depth, 256)) }, () => [some(256), some(256), some(256), some(2) ? 255 : some(256)]);
    const chunks = type === 3 ? [chunk("PLTE", Buffer.from(table.flatMap(c => c.slice(0, 3)))), chunk("tRNS", Buffer.from(table.map(c => c[3])))] : [];
    const how = { type, depth, table, interlaced: Number(!some(4)) };
    const canvas = new Uint8Array(4 * w * h), expected = [], frames = [];
    let elapsed = 0;
    for (let k = 1 + some(6); k; k--) {
        const first = !frames.length, f = { w: first ? w : 1 + some(w), h: first ? h : 1 + some(h), delay: some(300), unit: some(3) && some(1500), gone: some(3), blend: some(2) };
        f.x = some(w - f.w + 1);
        f.y = some(h - f.h + 1);
        const { rows, colors } = pixels(f.w, f.h, how);
        frames.push({ ...f, rows });
        const before = canvas.slice(), shown = Math.round(elapsed);
        const each = work => {
            for (let y = 0; y < f.h; y++) for (let x = 0; x < f.w; x++) work(4 * (y * f.w + x), 4 * ((y + f.y) * w + x + f.x));
        };
        each((from, to) => {
            const top = [...colors.subarray(from, from + 4)];
            canvas.set(f.blend ? over(top, [...canvas.subarray(to, to + 4)]) : top, to);
        });
        elapsed += f.delay * 1000 / (f.unit || 100);
        // Nobody sees the colors of transparent pixels, so the reader leaves them out.
        const visible = canvas.slice();
        for (let at = 0; at < visible.length; at += 4) if (!visible[at + 3]) visible.fill(0, at, at + 4);
        expected.push({ data: visible, ms: Math.round(elapsed) - shown });
        if (f.gone === 2) canvas.set(before);
        if (f.gone === 1) each((from, to) => canvas.fill(0, to, to + 4));
    }
    const poster = some(4) ? undefined : pixels(w, h, how).rows;
    const file = apngOf(w, h, { ...how, frames, poster, chunks, plays: some(3), size: some(2) ? Infinity : 1 + some(200) });
    const name = `APNG ${i}: ${frames.length} frames of ${w} × ${h}, type ${type}, depth ${depth}`;
    run(name, () => ({ frames: read(file, w, h, frames.length) })).frames.forEach(({ data, ms }, k) => {
        assert.equal(ms, expected[k].ms, name);
        assert.deepEqual(data, expected[k].data, `${name}: frame ${k}`);
    });
    if (i % 10 === 0) run(name + " to WebP", () => convert(v, file, "png", { ...all, format: "webp", quality: 90 }));
    // Damage must not lead to a wrong access.
    const damaged = Buffer.from(file);
    for (let k = 1 + some(3); k; k--) damaged[8 + some(damaged.length - 8)] = some(256);
    run(name + ", damaged", () => ({ ...convert(v, damaged.subarray(0, some(3) ? damaged.length : 1 + some(damaged.length)), "png",
        { ...all, format: "webp", quality: 90 }), status: 0 }));
}
console.log(`module: ${count} conversions without a wrong access`);
