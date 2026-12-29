// Files of all formats with any features, options for them, and the same files with damage. states.mjs converts them. The writers are those of the other tests.
import { deflateSync, inflateSync } from "node:zlib";
import { gifOf, randomGif } from "../screens.mjs";
import { film, gifFile, jpegFile, movie, pngFile as plainPng, recording, webpFile } from "../../native/test/readers/sources.mjs";
import { progressiveScans, randomFile, random as jpegRandom, sequentialScans } from "../../native/test/readers/writers/jpeg.mjs";
import { randomFrame, random as vp8Random, rareFrame, strongFrame, webp as vp8File, write as writeFrame } from "../../native/test/readers/writers/vp8.mjs";
import { chunk as webpChunk, randomPicture, random as webpRandom, riff } from "../../native/test/readers/writers/webp.mjs";
import { fits } from "../../src/engine/options.mjs";
import { chunk } from "./png.mjs";
import { fileOf, sourceFor, tiffFile } from "./files.mjs";
import { arithmeticFile } from "./jpegs.mjs";
import { largeFile, squares } from "./large.mjs";
import { picture } from "./pictures.mjs";
import { tiffKinds, tiffOf } from "./tiffs.mjs";

const bytesOf = pixels => Buffer.from(pixels.buffer, pixels.byteOffset, pixels.byteLength);
const still = ({ w, h, pixels }) => ({ w, h, frames: [{ x: 0, y: 0, w, h, pixels }] });
const plain = ({ w, h, pixels }) => ({ w, h, frames: [{ x: 0, y: 0, w, h, pixels: bytesOf(pixels), delay: 1, unit: 10, gone: 0, blend: 0 }], plays: 0 });
const kinds = ["photo", "photo", "walk", "walk", "text", "noise", "gradient", "mixed", "halves", "table"];

/** A picture as people have it. Large ones are needed for the lanes of the JPEG reader, and for bands. */
function photo(random, large) {
    const { one, between, often } = random, side = () => often(20) ? one([256, 512, 640]) : between(120, 640);
    return picture(random, { opaque: true, kind: one(kinds), ...large && { size: [side(), side()] } });
}

/* ---- JPEG ---- */

const factors = [[[1, 1], [1, 1], [1, 1]], [[2, 2], [1, 1], [1, 1]], [[2, 1], [1, 1], [1, 1]], [[1, 2], [1, 1], [1, 1]], [[4, 1], [1, 1], [1, 1]], [[2, 2], [2, 1], [1, 2]], [[4, 2], [1, 1], [2, 1]], [[4, 4], [1, 1], [1, 1]]];
/** One scan can have all components only if an MCU has at most ten squares (T.81, B.2.3). */
const together = own => own.reduce((sum, [across, down]) => sum + across * down, 0) <= 10;
const jpegs = {
    // Those of our writer
    own: (random, { maker }, large) => {
        const { one, often, between } = random;
        return maker.convert(plainPng(plain(photo(random, large))), { format: one(["jpeg", "baseline-jpeg"]), quality: often(50) ? between(1, 100) : one([75, 90, 95]), colors: one(["auto", "simple", "fine"]) }).data;
    },
    // libjpeg can write everything but scans of samples: 12 bits, arithmetic coding, restart markers, and any progression
    library(random, { library }, large) {
        const { one, often, some, between } = random, { w, h, pixels } = photo(random, large), data = bytesOf(pixels), count = one([1, 3, 3, 3, 3, 4]), bits = often(15) ? 12 : 8;
        const samples = new Uint16Array(w * h * count);
        for (let i = 0; i < w * h; i++) for (let k = 0; k < count; k++) samples[i * count + k] = data[4 * i + (k & 3)] * (bits === 12 ? 16 : 1);
        const own = count === 3 ? one(factors) : Array.from({ length: count }, () => [1, 1]), parts = own.map(([across, down]) => ({ across, down }));
        const across = Math.max(...own.map(f => f[0])), down = Math.max(...own.map(f => f[1])), row = Math.ceil(w / 8 / across), way = together(own) ? some(10) : 5 + some(5);
        jpegRandom.again(some(2 ** 31));
        // libjpeg wants at most 10 bits for later scans, and there is room for 128 scans.
        let scans = way < 5 ? [] : way < 6 ? sequentialScans({ parts }) : progressiveScans({ w, h, bits, parts }, { complete: often(85), most: 10 }).scans;
        if (scans.length > 128) scans = sequentialScans({ parts });
        // Any interval, whole rows, or so many markers that each piece of a lane has some
        const restart = often(50) ? one([1, 2, 3, 7, 8, 9, row, row, 2 * row, between(1, 4 * row * Math.ceil(h / 8 / down))]) : 0;
        return library.encoded({ w, h, count, samples }, { bits, space: count === 1 ? "gray" : count === 3 ? one(["ycc", "ycc", "rgb"]) : one(["cmyk", "ycck"]), quality: often(50) ? between(1, 100) : one([75, 90, 95]),
            factors: own, restart: Math.min(65535, restart), optimize: often(40), arithmetic: bits === 8 && often(30), scans });
    },
    // Any levels, codes, factors and segments
    any(random) {
        const { some, between, often } = random;
        jpegRandom.again(some(2 ** 31));
        return randomFile(between(1, 40), between(1, 40), often(50)).file;
    },
    apart(random) {
        const { one, often, between } = random, image = picture(random, { most: 2500, opaque: true }), own = one([[[1, 1]], ...factors]).slice(0, one([1, 3, 3]));
        return jpegFile(plain(image), { bits: one([8, 8, 12]), factors: own, step: one([1, 3, 20]), scans: one(["each", ...together(own) ? ["one", "one", "progressive", ...often(20) ? ["many"] : []] : []]), every: often(50) ? between(1, 40) : 0 });
    },
    samples(random) {
        const { one, some } = random, { w, h, pixels } = picture(random, { most: 1500, opaque: true }), data = bytesOf(pixels);
        return arithmeticFile(Array.from({ length: one([1, 3]) }, (_, k) => Uint8Array.from({ length: w * h }, (_, i) => data[4 * i + k])), w, h, 1 + some(7));
    },
};

/* ---- SVG ---- */

const pictureIn = random => `<image x="${random.some(20)}" width="${random.between(1, 60)}" height="30" href="data:image/png;base64,${plainPng(plain(picture(random, { most: 300 }))).toString("base64")}"/>`;
/** Shapes, texts, styles, gradients, filters, patterns, masks, markers and pictures that refer to each other */
export function svgFor(random) {
    const { some, one, often, between } = random, ids = ["a", "b", "c", "d"], number = () => one([some(60), some(600) / 10, -some(20), 0, one([0.001, 1e3, 1e9, "1e40", "nan"])]);
    const place = () => some(600) / 10, color = () => one(["red", "#38d", "#a1b2c380", "rgb(1 2 3/50%)", "hsl(20 50% 40%)", "currentColor", "none", `url(#${one(ids)})`, `url(#${one(ids)}) blue`]);
    const path = () => Array.from({ length: 1 + some(9) }, (_, i) => `${i ? one(["L", "l", "H", "v", "C", "c", "S", "Q", "t", "A", "a", "M", "z"]) : "M"}`).map(c => c + Array.from({ length: { H: 1, v: 1, C: 6, c: 6, S: 4, Q: 4, A: 7, a: 7, z: 0 }[c] ?? 2 }, (_, i) => /a/i.test(c) && (i === 3 || i === 4) ? some(2) : often(4) ? number() : place()).join(" ")).join("");
    const style = () => [["fill", color], ["stroke", color], ["stroke-width", number], ["opacity", () => some(12) / 10], ["fill-rule", () => "evenodd"], ["stroke-dasharray", () => `${some(9)} ${some(5)}`], ["stroke-linejoin", () => one(["round", "bevel", "miter"])],
        ["transform", () => one([`rotate(${some(360)})`, `scale(${number()})`, `matrix(1 .2 .3 1 ${place()} 3)`, "skewX(30)"])], ["mask", () => `url(#${one(ids)})`], ["clip-path", () => `url(#${one(ids)})`], ["filter", () => `url(#${one(ids)})`], ["marker-mid", () => `url(#${one(ids)})`],
        ["class", () => one(ids)], ["style", () => `mix-blend-mode:${one(["hue", "multiply", "screen"])};fill:${color()}`]].filter(() => often(18)).map(([name, value]) => ` ${name}="${value()}"`).join("");
    const shape = () => one([() => `<rect x="${place()}" y="${place()}" width="${place()}" height="${place()}" rx="${some(9)}"${style()}/>`, () => `<circle cx="${place()}" cy="${place()}" r="${some(30)}"${style()}/>`, () => `<path d="${path()}"${style()}/>`, () => `<path d="${path()}"${style()}/>`,
        () => `<text x="${place()}" y="${place()}" font-size="${some(40)}"${style()}>${one(["Kotsubu", "a&amp;b", "<tspan dy='4'>x</tspan>y", "あ"])}</text>`, () => `<use href="#${one(ids)}"${style()}/>`, () => `<polyline points="${Array.from({ length: some(12) }, place).join(",")}"${style()}/>`, () => pictureIn(random)])();
    const content = depth => Array.from({ length: 1 + some(4) }, () => depth && often(30) ? `<g${style()}>${content(depth - 1)}</g>` : shape()).join(""), stops = `<stop stop-color="${one(["red", "#123"])}"/><stop offset=".${some(10)}" stop-color="blue" stop-opacity=".5"/><stop offset="1" stop-color="lime"/>`;
    const definitions = ids.map(id => one([() => `<linearGradient id="${id}" spreadMethod="${one(["pad", "reflect", "repeat"])}" x2="${number()}">${stops}</linearGradient>`, () => `<radialGradient id="${id}" fx=".${some(10)}" r=".${some(10)}">${stops}</radialGradient>`,
        () => `<pattern id="${id}" width=".${1 + some(9)}" height="${1 + some(20)}" patternUnits="${one(["userSpaceOnUse", "objectBoundingBox"])}">${content(0)}</pattern>`, () => `<mask id="${id}">${content(0)}</mask>`, () => `<clipPath id="${id}">${content(0)}</clipPath>`,
        () => `<marker id="${id}" markerWidth="${some(9)}" markerHeight="9" orient="auto">${content(0)}</marker>`, () => `<symbol id="${id}" viewBox="0 0 9 ${some(20)}">${content(0)}</symbol>`, () => `<g id="${id}">${content(1)}</g>`,
        () => `<filter id="${id}">${Array.from({ length: 1 + some(3) }, () => one([`<feGaussianBlur stdDeviation="${number()}"/>`, `<feOffset dx="${number()}" result="o"/>`, `<feTurbulence baseFrequency=".${some(100)}" numOctaves="${some(5)}"/>`, '<feMerge><feMergeNode/><feMergeNode in="SourceGraphic"/></feMerge>',
            `<feColorMatrix type="hueRotate" values="${some(360)}"/>`, `<feMorphology radius="${some(9)}" operator="${one(["dilate", "erode"])}"/>`, `<feDisplacementMap in2="SourceGraphic" scale="${number()}"/>`, `<feConvolveMatrix order="3" kernelMatrix="1 1 1 1 ${some(9)} 1 1 1 1"/>`,
            `<feDiffuseLighting surfaceScale="${some(9)}"><fePointLight x="9" y="9" z="${some(40)}"/></feDiffuseLighting>`, '<feTile/>', `<feImage href="#${one(ids)}"/>`, '<feComposite in2="SourceAlpha" operator="arithmetic" k1=".5" k2=".7"/>'])).join("")}</filter>`])()).join("");
    const [w, h] = [between(1, 90), between(1, 90)], css = often(30) ? `<style>.${one(ids)}{fill:${color()};stroke-width:${some(5)}}#${one(ids)}>rect{opacity:.5}</style>` : "";
    const size = one([`width="${w}" height="${h}"`, `viewBox="0 0 ${w} ${h}"`, `width="${w}" viewBox="${number()} 0 60 60" preserveAspectRatio="${one(["none", "xMinYMax slice", "xMidYMid"])}"`, 'width="50%"']);
    const entity = often(20);
    return Buffer.from(`${entity ? '<?xml version="1.0"?><!DOCTYPE svg [<!ENTITY e "<g/>">]>' : ""}<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" ${size}>${css}<defs>${definitions}</defs>${content(2)}${entity ? "&e;" : ""}</svg>`);
}

/* ---- All formats ---- */

/** Screenshots, whose rows are often like the ones above them. Some code only looks for that from 64 columns on. */
const screens = ({ one, between }) => ({ size: [between(60, 420), between(20, 260)], kind: one(["text", "text", "rows", "tiles", "runs", "flat", "mixed", "halves", "gradient"]) });
/** A wide picture whose bands have nothing in common, from noise to a single color. Code that stops to look for equal rows in one of them has to begin again in the next one. */
function bands(random, how) {
    const { one, between, often } = random, w = often(70) ? between(300, 1400) : between(60, 300), h = between(8, 220), pixels = new Uint32Array(w * h);
    for (let y = 0; y < h;) {
        const tall = Math.min(h - y, between(1, 1 + (h >> 1)));
        // Most screens have white or black areas.
        if (often(35)) pixels.fill(one([0xffffffff, 0xffffffff, 0xff000000]), w * y, w * (y + tall));
        else pixels.set(picture(random, { size: [w, tall], kind: one(["noise", "photo", "text", "rows", "flat", "tiles", "runs"]), ...how }).pixels, w * y);
        y += tall;
    }
    return { w, h, pixels };
}
/** A line at an edge, or in the row or column next to it, over a part of the picture */
function edged({ one, some, often }, { w, h, pixels }) {
    for (let n = one([1, 1, 2]); n--;) {
        const color = (one([0, 0xffffff, some(2 ** 24)]) | 0xff000000) >>> 0, start = some(4) ? 0 : some(100) / 100, end = start + (1 - start) * (often(50) ? 1 : some(100) / 100);
        if (often(70)) { const y = Math.min(h - 1, Math.max(0, one([0, 0, 0, 1, h - 1, h - 1, h - 2]))); pixels.fill(color, w * y + Math.floor(w * start), w * y + Math.ceil(w * end)); }
        else { const x = one([0, w - 1]); for (let y = Math.floor(h * start); y < h * end; y++) pixels[w * y + x] = color; }
    }
}
const pictureFor = (random, kind, { maker }) => {
    const how = { opaque: kind === "bmp" || random.often(40), simple: kind === "gif" };
    const source = { ...sourceFor(random), kind, ...random.often(30) && { interlaced: true } }, image = random.often(25) ? bands(random, how) : picture(random, { most: 6000, ...random.often(30) && screens(random), ...how });
    if (random.often(35)) edged(random, image);
    return fileOf(still(image), source, maker);
};
/** An animation in one of the formats that have them. Recordings only change a little. */
export function movieFor(random, kind, count = 2 + random.some(9)) {
    const { some, often } = random, simple = kind === "gif", way = some(10);
    return way < 3 ? recording(random, 24 + some(80)) : way < 5 ? film(random, 16 + some(60), often(50), simple) : movie(random, count, { side: 8 + some(80), simple, even: kind === "webp", opaque: often(40) });
}
/** Frames of a WebP file are files of their own, with losses or without. */
function moving(random, kind, { maker }) {
    const all = movieFor(random, kind), file = ({ w, h, pixels }) => Buffer.from(maker.convert(plainPng({ w, h, frames: [{ x: 0, y: 0, w, h, pixels }], plays: 0 }), { quality: random.one([40, 80, 100]) }).data);
    if (kind === "webp") return webpFile({ ...all, frames: all.frames.map(f => ({ ...f, file: file(f) })) });
    return kind === "gif" ? gifFile(all) : plainPng(all);
}
const gifFrom = ({ w, h, colors, frames }) => gifOf(w, h, colors, frames);
const makers = {
    jpeg: (random, tools) => {
        const name = random.one(["own", "own", "own", "library", "library", "library", "library", "library", "any", "any", "apart", "samples"]);
        return [name, jpegs[name](random, tools, random.often(45))];
    },
    png: (random, tools) => random.often(70) ? ["still", pictureFor(random, "png", tools)] : ["moving", moving(random, "png", tools)],
    gif: (random, tools) => random.often(35) ? ["still", pictureFor(random, "gif", tools)] : random.often(40) ? ["moving", gifFrom(randomGif(random.some))] : ["moving", moving(random, "gif", tools)],
    webp(random, tools) {
        const { maker } = tools;
        const { some, one, often, between } = random, way = some(10);
        if (way < 2) return vp8Random.again(some(2 ** 31)), ["vp8", vp8File(writeFrame(one([randomFrame, randomFrame, randomFrame, rareFrame, strongFrame])()))];
        if (way < 4) return webpRandom.again(some(2 ** 31)), ["vp8l", riff(webpChunk("VP8L", randomPicture(between(1, 60), between(1, 60))))];
        if (way < 7) return ["moving", often(50) ? moving(random, "webp", tools) : maker.convert(moving(random, "png", tools), { quality: one([60, 90, 100]) }).data];
        return ["own", maker.convert(plainPng(plain(picture(random, { most: often(10) ? 90000 : 6000 }))), { quality: one([1 + some(100), 80, 90, 100]), effort: one(["balanced", "fast", "small"]) }).data];
    },
    tiff(random, tools) {
        const { one, often, between, some } = random, way = some(10);
        if (way < 5) { const kind = way < 2 ? "fax" : one(tiffKinds); return [kind, tiffOf(kind, random).file]; }
        if (way < 8) return ["still", pictureFor(random, "tiff", tools)];
        // A JPEG file in each tile
        const side = 16 * between(1, 4), w = between(1, 90), h = between(1, 90), count = Math.ceil(w / side) * Math.ceil(h / side), photos = [];
        // The tags say that there are colors, and our writer leaves them out if a picture has none.
        while (photos.length < count) {
            const file = Buffer.from(tools.maker.convert(plainPng(plain(picture(random, { size: [side, side], kind: one(kinds), opaque: true }))), { format: one(["jpeg", "baseline-jpeg"]), quality: between(20, 100) }).data);
            if (file[Math.max(file.indexOf("\xff\xc0", 0, "latin1"), file.indexOf("\xff\xc2", 0, "latin1")) + 9] === 3) photos.push(file);
        }
        return ["photos", tiffFile(still({ w, h, pixels: new Uint32Array(w * h).fill(0xff000000) }), { tiled: side, rows: side, photos })];
    },
    bmp: (random, tools) => ["still", pictureFor(random, "bmp", tools)],
    svg: random => ["drawing", svgFor(random)],
    photo: (random, tools) => ["photo", jpegs[random.one(["own", "library"])](random, tools, true)],
    // A few very large ones, which need much memory or are refused
    large(random) {
        const { one, between } = random, kind = one(["png", "gif", "bmp"]), bits = kind === "gif" ? 8 : one([1, 8, 24]), [w, h] = [between(1500, 5000), between(400, 2200)], colors = [0xff000000 + 0x223344, 0xffeeddcc];
        return ["large", largeFile(kind, bits, w, h, squares(w, h, between(5, 200), colors, bits === 24 && random.often(30) ? 77 : undefined), colors)];
    },
};
const weights = { jpeg: 40, png: 14, gif: 9, webp: 16, tiff: 12, bmp: 3, svg: 6 };
const list = Object.entries(weights).flatMap(([kind, n]) => Array(n).fill(kind));
export const formats = Object.keys(weights);

/** A valid file: { kind, name, file } */
export function fileFor(random, tools, kind = random.one(list)) {
    const [name, data] = makers[kind](random, tools), file = Buffer.from(data);
    return { kind: kind === "photo" ? "jpeg" : kind === "large" ? file[0] === 0x89 ? "png" : file[0] === 0x47 ? "gif" : "bmp" : kind, name, file };
}

/** The width that is in the head of a file, if it's easy to find */
export const widthOf = (file, kind) => file.length < 26 ? 0 : kind === "png" ? file.readUInt32BE(16) : kind === "gif" ? file.readUInt16LE(6) : kind === "bmp" ? file.readUInt32LE(18) : 0;

/** Options as a user can give them. `w` is the width of the source, if it's known: often the result is only a little smaller. */
export function optionsFor(random, only, w = 0) {
    const { one, some, often, between } = random, options = { format: only ?? one(["webp", "webp", "webp", "png", "jpeg", "baseline-jpeg"]) }, side = () => one([1, 2, 7, 16, 32, 33, between(1, 100), between(1, 100), between(30, 400), between(30, 400), between(30, 400)]);
    if (often(80)) options.quality = one([between(1, 100), 60, 80, 90, 95, 100]);
    if (often(45)) options.width = w > 8 && w < 8000 && often(60) ? between(w >> 2, w) : side();
    if (often(25)) options.height = side();
    if (often(40)) options.effort = one(["balanced", "fast", "small"]);
    if (often(30)) options.colors = one(["auto", "simple", "fine"]);
    if (often(25)) { const lossless = one([true, false, "auto"]); if (fits(options.format, lossless)) options.lossless = lossless; }
    return options;
}

/* ---- Damage ---- */

/** Numbers that code has to be careful with, in `size` bytes */
const extreme = [0, 1, 2, 127, 128, 255, 256, 257, 32767, 32768, 65535, 65536, 8191, 8192, 8193, 0xffffff, 0x7fffffff, 0x80000000, 0xfffffffe, 0xffffffff];
function setNumber(file, at, size, value, big) {
    for (let i = 0; i < size && at + i < file.length; i++) file[at + (big ? size - 1 - i : i)] = value / 2 ** (8 * i) & 255;
}

/** Places of numbers in a file: headers and lengths of chunks, segments, blocks and tags. Changes there reach much more than those of coded data. */
export function fields(file, kind) {
    if (file.length < 8) return [];
    const found = [], add = (at, size, big) => { if (at >= 0 && at + size <= file.length) found.push([at, size, big]); };
    if (kind === "png") for (let at = 8; at + 12 <= file.length && found.length < 400; at += 12 + file.readUInt32BE(at)) {
        add(at, 4, true);
        const name = file.toString("latin1", at + 4, at + 8), of = { IHDR: [4, 4, 1, 1, 1, 1, 1], fcTL: [4, 4, 4, 4, 4, 2, 2, 1, 1], acTL: [4, 4], gAMA: [4], fdAT: [4] }[name] ?? [];
        of.reduce((to, size) => (add(to, size, true), to + size), at + 8);
    }
    if (kind === "jpeg") for (let at = 0; (at = file.indexOf(255, at)) >= 0 && at + 4 < file.length && found.length < 400; at++) if (file[at + 1] >= 0xc0 && file[at + 1] !== 255) {
        add(at + 1, 1), add(at + 2, 2, true);
        if (file[at + 1] < 0xd0 || file[at + 1] > 0xd9) for (let i = 4; i < 20; i++) add(at + i, 1);
        if (file[at + 1] < 0xd0) add(at + 5, 2, true), add(at + 7, 2, true);
    }
    if (kind === "gif") {
        for (const at of [6, 8]) add(at, 2);
        add(10, 1);
        for (let at = 13; at < file.length && found.length < 400; at++) if (file[at] === 0x2c || file[at] === 0x21 && file[at + 1] === 0xf9) { for (let i = 1; i < 9; i += 2) add(at + i, 2); add(at + 9, 1), add(at + 10, 1), add(at + 3, 1); }
    }
    if (kind === "webp") {
        add(4, 4);
        for (let at = 12; at + 8 <= file.length && found.length < 400;) {
            const name = file.toString("latin1", at, at + 4), size = file.readUInt32LE(at + 4);
            add(at + 4, 4);
            for (let i = 0; i < 16; i++) add(at + 8 + i, i % 3 ? 1 : 3);
            // Frames have chunks inside of them.
            at += name === "ANMF" ? 24 : 8 + size + (size & 1);
        }
    }
    if (kind === "bmp") for (let at = 2; at < 70; at += 2) add(at, at % 4 ? 4 : 2);
    if (kind === "tiff") {
        const big = file[0] === 0x4d, u16 = at => at + 2 <= file.length ? big ? file.readUInt16BE(at) : file.readUInt16LE(at) : 0, at = big ? file.readUInt32BE(4) : file.readUInt32LE(4);
        add(4, 4, big), add(at, 2, big);
        for (let i = 0; i < Math.min(60, u16(at)); i++) { const tag = at + 2 + 12 * i; add(tag, 2, big), add(tag + 2, 2, big), add(tag + 4, 4, big), add(tag + 8, 4, big), add(tag + 8, 2, big); }
    }
    return found;
}

/** Take a PNG file apart, change the filtered rows, and put it together again, so that the damage is behind the checksums. */
function insidePng(file, change) {
    const chunks = [];
    for (let at = 8; at + 12 <= file.length;) { const n = file.readUInt32BE(at); if (at + 12 + n > file.length) return file; chunks.push([file.toString("latin1", at + 4, at + 8), file.subarray(at + 8, at + 8 + n)]); at += 12 + n; }
    const first = chunks.findIndex(([name]) => name === "IDAT"), data = chunks.filter(([name]) => name === "IDAT").map(([, data]) => data);
    if (first < 0) return file;
    let rows;
    try { rows = inflateSync(Buffer.concat(data)); } catch { return file; }
    const changed = [...chunks.slice(0, first), ["IDAT", deflateSync(change(rows), { level: 1 })], ...chunks.slice(first).filter(([name]) => name !== "IDAT")];
    return Buffer.concat([file.subarray(0, 8), ...changed.map(([name, data]) => chunk(name, data))]);
}
function checksums(file) {
    for (let at = 8; at + 12 <= file.length;) {
        const n = file.readUInt32BE(at);
        if (at + 12 + n > file.length) return file;
        file.set(chunk(file.toString("latin1", at + 4, at + 8), file.subarray(at + 8, at + 8 + n)).subarray(-4), at + 8 + n);
        at += 12 + n;
    }
    return file;
}

const changes = {
    cut: ({ some, often }, file) => file.subarray(0, often(30) ? some(Math.min(200, file.length)) : some(file.length)),
    bytes: ({ some, one, between }, file) => { for (let n = one([1, 1, 1, 2, 4, 20]); n--;) file[some(file.length)] = one([0, 255, some(256), some(256)]); return file; },
    bits: ({ some, one }, file) => { for (let n = one([1, 1, 2, 3]); n--;) file[some(file.length)] ^= 1 << some(8); return file; },
    // With the first bytes of a file, most damage of the head
    head: ({ some, one }, file) => { for (let n = one([1, 1, 2, 3]); n--;) file[some(Math.min(file.length, 200))] = one([0, 1, 255, some(256)]); return file; },
    range: ({ some, one }, file) => { const at = some(file.length); return file.fill(one([0, 255, some(256)]), at, Math.min(file.length, at + 1 + some(one([4, 64, 3000])))); },
    // The first part of one file and the last one of another
    join: ({ some }, file, other) => Buffer.concat([file.subarray(0, some(file.length)), other.subarray(some(other.length))]),
    more: ({ some, noise, one }, file) => { const at = some(file.length + 1); return Buffer.concat([file.subarray(0, at), noise(1 + some(one([2, 40]))), file.subarray(at)]); },
    less: ({ some, one }, file) => { const at = some(file.length); return Buffer.concat([file.subarray(0, at), file.subarray(at + 1 + some(one([2, 40, 2000])))]); },
    // A part comes again: a scan, a frame, or a table
    again({ some }, file) { const at = some(file.length), end = at + 1 + some(Math.min(4000, file.length - at)), to = some(file.length); return Buffer.concat([file.subarray(0, to), file.subarray(at, end), file.subarray(to)]); },
    number(random, file, other, kind) {
        const { one, some, often } = random, all = fields(file, kind);
        if (!all.length) return changes.head(random, file);
        for (let n = one([1, 1, 1, 2, 3]); n--;) {
            const [at, size, big] = one(all);
            let old = 0;
            for (let i = 0; i < size; i++) old = old * 256 + file[big ? at + i : at + size - 1 - i];
            setNumber(file, at, size, often(40) ? Math.max(0, old + one([-1, 1, -2, 2, 8, -8, old])) : one(extreme), big);
        }
        return file;
    },
};
const changing = ["cut", "cut", "bytes", "bytes", "bytes", "bits", "bits", "head", "range", "join", "more", "less", "again", "number", "number", "number", "number"];

/** A copy of a file with one or two kinds of damage: { file, how }. `other` is another file, mostly of the same format. */
export function damaged(random, { file, kind }, other) {
    const { one, often } = random, how = [one(changing), ...often(25) ? [one(changing)] : []];
    let copy = Buffer.from(file);
    if (kind === "png" && often(35)) {
        const inside = one(["cut", "bytes", "bits", "range", "more", "less"]);
        return { file: insidePng(copy, rows => changes[inside](random, Buffer.from(rows), rows, "")), how: ["rows", inside] };
    }
    for (const name of how) if (copy.length) copy = Buffer.from(changes[name](random, copy, other, kind));
    if (kind === "png" && often(85)) copy = checksums(copy);
    return { file: copy, how };
}
