// Does native/proofs/Spec/Gif.lean say the same about GIF files as other programs?
//
// Files come from a writer here, which also says what they show, and from the encoders of ffmpeg and sharp.
// These programs and our package have to show the same as the definition. Other files break a single rule, or
// have random changes.
import { execFileSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { alike, bySharp, check, defined, each, encoded, ffmpeg, finish, oursMoving, reason, table } from "./programs.mjs";
import { clearsToColor } from "../../../test/properties/shots.mjs";
import { chanceFor, forEachFrame, many } from "./sources.mjs";
import sharp from "sharp";

const { some, one, between, often, noise } = chanceFor(89), build = new URL("../../../build/", import.meta.url).pathname;

// What programs do in their own way. Their screens only count for files without any of this. Each habit has to
// matter for some file, or it doesn't belong here.
const habits = {
    ffmpeg: {
        "start": "the screen starts with the background color if the first image has no transparent color",
        "background": "disposal 2 leaves the background color if the image has no transparent color",
        "method 4": "disposal method 4 means nothing",
        "joined": "an image without an extension belongs to the same frame as the one before",
        "no blocks": "an extension without any sub-block hides what follows",
        "no table": "a color table has to be there",
        "text": "a control extension for a text counts for the next image",
        "empty": "an image without pixels covers the whole screen",
    },
    sharp: {
        "opaque": "there is no alpha if no image has a transparent color",
        "background": "disposal 2 leaves the background color if the image has no transparent color",
        "size 1": "codes that start with 2 bits get longer one code later",
        "no end": "without an end code, the last indices are missing",
        "text": "a control extension for a text counts for the next image",
        "no color": "an index without a color in any table removes what is behind it",
    },
    "our package": {},
};

/* ---- Write files ---- */

const u16 = (...values) => Buffer.from(Uint16Array.from(values).buffer);

// Codes with their widths, as bytes
function pack(codes) {
    const data = [];
    let bits = 0, size = 0;
    for (const [code, width] of codes) {
        bits |= code << size;
        for (size += width; size >= 8; size -= 8, bits >>= 8) data.push(bits & 255);
    }
    return Buffer.from(size ? [...data, bits] : data);
}

// The strings with an LZW code after a clear code (appendix F). They have a character for each index.
class Strings {
    constructor(bits) {
        this.codes = new Map(many(1 << bits, i => [String.fromCharCode(i), i]));
        [this.free, this.width, this.last] = [(1 << bits) + 2, bits + 1, ""];
    }
    // The length of the longest string that starts here
    longest(indices, at) {
        let n = 1;
        while (at + n < indices.length && this.codes.has(indices.slice(at, at + n + 1))) n++;
        // The last string and its first index have a code as soon as it's used.
        const next = this.last + this.last.slice(0, 1);
        return this.last && this.free < 4096 && indices.startsWith(next, at) ? Math.max(n, next.length) : n;
    }
    // The code of a string and its width. A longer string gets a code, too.
    write(string) {
        const code = this.codes.get(string) ?? this.free, { width } = this, next = this.last + string[0];
        if (this.last && this.free < 4096) {
            if (!this.codes.has(next)) this.codes.set(next, this.free);
            this.free++;
        }
        this.last = string;
        this.width = Math.min(12, Math.max(width, 32 - Math.clz32(this.free)));
        return [code, width];
    }
}

// Pack indices, with clear codes and short strings as often as `clear` and `cut` say. A full table is cleared, or kept.
function lzw(all, bits, { start = true, end = true, clear = 0, cut = 0, keep = false } = {}) {
    const indices = String.fromCharCode(...all), special = 1 << bits, codes = start ? [[special, bits + 1]] : [];
    let strings = new Strings(bits);
    for (let at = 0; at < indices.length;) {
        if (strings.last && (often(clear) || strings.free === 4096 && !keep)) {
            codes.push([special, strings.width]);
            strings = new Strings(bits);
        }
        const longest = strings.longest(indices, at), n = often(cut) ? between(1, longest) : longest;
        codes.push(strings.write(indices.slice(at, at + n)));
        at += n;
    }
    return pack(end ? [...codes, [special + 1, strings.width]] : codes);
}

// Codes that no encoder would choose, for example a second one for the same string, and their indices
function randomCodes(bits, count) {
    const clear = 1 << bits, first = [...many(clear, i => [i]), [], []], codes = [], indices = [];
    let strings = [...first], last = [];
    // The largest code that is possible now, and codes with its width
    const most = () => last.length ? Math.min(4095, strings.length) : clear + 1, add = code => codes.push([code, 32 - Math.clz32(most())]);
    for (let i = 0; i < count; i++) {
        if (last.length && !some(2 * count)) {
            add(clear);
            [strings, last] = [[...first], []];
            continue;
        }
        const code = last.length ? one([some(clear), between(Math.min(clear + 2, most()), most()), most()]) : some(clear);
        add(code);
        const string = strings[code] ?? [...last, last[0]];
        if (last.length && strings.length < 4096) strings.push([...last, string[0]]);
        for (const index of string) indices.push(index);
        last = string;
    }
    add(clear + 1);
    return [pack(codes), indices];
}

function subBlocks(data, most = 255) {
    const parts = [];
    for (let at = 0; at < data.length;) {
        const part = data.subarray(at, at += most < 255 ? between(1, most) : 255);
        parts.push(Buffer.of(part.length), part);
    }
    return Buffer.concat([...parts, Buffer.alloc(1)]);
}

// The packed fields for a table with 2 to 256 colors, and its bytes
const colorTable = colors => colors ? [0x80 | 31 - Math.clz32(colors.length - 1), Buffer.from(colors.flat())] : [0, Buffer.alloc(0)];

function image([x, y, w, h], data, { bits = 2, colors, interlaced = false, most } = {}) {
    const [packed, table] = colorTable(colors);
    return Buffer.concat([Buffer.of(0x2c), u16(x, y, w, h), Buffer.of(packed | interlaced << 6), table, Buffer.of(bits), subBlocks(data, most)]);
}
const extension = (label, ...blocks) => Buffer.concat([Buffer.of(0x21, label), ...blocks.flatMap(block => [Buffer.of(block.length), Buffer.from(block)]), Buffer.alloc(1)]);
const control = (method = 0, clear, delay = 0, flags = 0) => extension(0xf9, Buffer.concat([Buffer.of(flags | method << 2 | (clear !== undefined)), u16(delay), Buffer.of(clear ?? 0)]));
const loops = (count, name = "NETSCAPE2.0") => extension(0xff, name, Buffer.concat([Buffer.of(1), u16(count)]));

function gif(w, h, blocks, { colors, version = "GIF89a", flags = 0, background = 0, aspect = 0, end = ";" } = {}) {
    const [packed, table] = colorTable(colors);
    return Buffer.concat([Buffer.from(version), u16(w, h), Buffer.of(packed | flags, background, aspect), table, ...blocks, Buffer.from(end)]);
}

/* ---- Random files ----
 * A case has a file, what it has to show, and the habits of other programs that may matter. */

const passes = [[8, 0], [8, 4], [4, 2], [2, 1]];
const text = extension(1, Buffer.concat([u16(0, 0, 8, 8), Buffer.of(8, 8, 1, 0)]), "Text"), empty = extension(0xfe);
const others = [extension(0xfe, "A comment", "; and more"), extension(0xff, "XMP DataXMP", "abc"), empty, extension(0x99, "?"),
    extension(0xff, "NETSCAPE2.0", Buffer.of(2, 0, 1, 0, 0)), extension(0xff, "NETSCAPE2.1", Buffer.of(1, 5, 0))];
const randomTable = () => many(1 << one([1, 1, 2, 2, 3, 4, 5, 6, 7, 8]), () => [...noise(3)]);

// Noise, runs, stripes, or a single color
function randomIndices(w, h, known) {
    const kind = some(4), few = many(between(1, 5), () => one(known)), [a, b] = [between(1, 4), between(1, 4)], all = [];
    if (kind === 0) return many(w * h, () => one(known));
    if (kind === 2) return many(w * h, i => few[(Math.floor(i % w / a) + Math.floor(Math.floor(i / w) / b)) % few.length]);
    while (all.length < w * h) all.push(...Array(kind === 1 ? between(1, 40) : w).fill(kind === 1 ? one(few) : few[0]));
    return all.slice(0, w * h);
}

// The rows in the order of the data
function inFile(indices, w, h, interlaced) {
    const order = interlaced ? passes.flatMap(([step, first]) => many(Math.ceil(Math.max(0, h - first) / step), i => first + step * i)) : many(h, y => y);
    return order.flatMap(y => indices.slice(w * y, w * (y + 1)));
}

const shades = (indices, colors, clear) => Buffer.from(indices.flatMap(i => i === clear ? [0, 0, 0, 0] : [...colors[i], 255]));

// The blocks of an image, and the step that they stand for
function randomFrame(w, h, table, first, odd) {
    let place = often(first ? 90 : 30) ? [0, 0, w, h] : [some(w), some(h)];
    if (!place[2]) place.push(between(1, w - place[0]), between(1, h - place[1]));
    if (often(3)) {
        odd.add("empty");
        place = [place[0], place[1], ...one([[0, 0], [0, place[3]], [place[2], 0]])];
    }
    const [, , across, down] = place, local = often(30) || !table && often(80) ? randomTable() : undefined, colors = local ?? table ?? [[0, 0, 0], [255, 255, 255]];
    if (!local && !table) odd.add("no table");
    const need = Math.max(2, 32 - Math.clz32(colors.length - 1));
    let bits = often(30) ? between(need, 8) : need;
    if (bits === 2 && colors.length === 2 && often(20)) {
        odd.add("size 1");
        bits = 1;
    }

    // The extensions
    let method = one([0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 3, between(4, 7)]), delay = one([0, 1, 2, 7, 10, 300, 65535]), clear = often(60) ? some(1 << bits) : undefined;
    const blocks = many(one([0, 0, 0, 0, 1, 2]), () => one(others));
    if (often(5)) {
        if (often(80)) {
            odd.add("text");
            blocks.push(control(some(8), some(4), 5));
        }
        blocks.push(text);
    }
    if (often(85)) blocks.push(control(method, clear, delay, one([0, 0, 0, 2, 0xe0])));
    else {
        [method, delay, clear] = [0, 10, undefined];
        if (!first) odd.add("joined");
    }
    if (often(10)) blocks.push(one(others));
    if (method === 4) odd.add("method 4");
    if (method === 2 && clear === undefined) odd.add("background");
    if (first && clear === undefined && (across !== w || down !== h || method > 2)) odd.add("start");

    // The pixels
    const known = many(colors.length, i => i), interlaced = often(30);
    if (clear !== undefined) known.push(clear);
    const indices = randomIndices(across, down, known), stored = inFile(indices, across, down, interlaced), end = often(95);
    if (!end) odd.add("no end");
    if (often(3)) stored.push(...many(between(1, 9), () => one(stored.length ? stored : [0])));
    const data = [lzw(stored, bits, { start: often(80), end, clear: one([0, 0, 2]), cut: one([0, 0, 30]), keep: often(50) })];
    if (end && often(5)) data.push(noise(one([1, 9, 300])));
    blocks.push(image(place, Buffer.concat(data), { bits, colors: local, interlaced, most: one([255, 255, 254, 9]) }));
    const after = ["keep", "keep", "clear", "restore", "restore", "keep", "keep", "keep"][method], time = 10 * delay;
    // A transparent pixel stands for an image without any.
    const step = indices.length ? { place, after, time, pixels: shades(indices, colors, clear) } : { place: [0, 0, 1, 1], after: "keep", time, pixels: Buffer.alloc(4) };
    return { blocks, clear, step };
}

function randomCase() {
    const most = one([9, 9, 30]), w = between(1, most), h = between(1, most), colors = often(80) ? randomTable() : undefined;
    const blocks = [], steps = [], odd = new Set();
    let opaque = true, plays = 1;
    many(one([1, 1, 2, 3, 4]), number => {
        if (often(10)) {
            const count = one([0, 1, 2, 65535]);
            plays = count ? count + 1 : null;
            blocks.push(loops(count, one(["NETSCAPE2.0", "ANIMEXTS1.0"])));
        }
        const frame = randomFrame(w, h, colors, !number, odd);
        blocks.push(...frame.blocks);
        steps.push(frame.step);
        opaque &&= frame.clear === undefined;
    });
    if (opaque && shown({ w, h, steps }).some(screen => screen.some((v, i) => i % 4 === 3 && !v))) odd.add("opaque");
    if (often(10)) blocks.push(one([...others, control(1, 2, 3)]));
    if (blocks.includes(empty)) odd.add("no blocks");
    const data = gif(w, h, blocks, { colors, version: one(["GIF87a", "GIF89a"]), flags: some(16) << 3, background: colors ? some(colors.length) : 0,
        aspect: one([0, 0, 49, 99]), end: one([";", ";", ";,garbage"]) });
    return { data, w, h, steps, plays, odd };
}

// Files for features that need a certain size, or that are rare
function chosen() {
    const colors = many(256, i => [i, 255 - i, i >> 1]), cases = [];
    const step = (indices, { w = 2, h = 1, clear, after = "keep", time = 100 } = {}) => ({ place: [0, 0, w, h], after, time, pixels: shades(indices, colors, clear) });
    const add = (data, w, h, steps, ...odd) => cases.push({ data, w, h, steps, plays: 1, odd: new Set(odd) });
    const single = (w, h, indices, { bits = 8, interlaced = false, data = lzw(inFile(indices, w, h, interlaced), bits), odd = [] } = {}) =>
        add(gif(w, h, [image([0, 0, w, h], data, { bits, interlaced })], { colors }), w, h, [step(indices, { w, h })], ...odd);

    // Noise fills the table. It's cleared, or stays as it is.
    for (const keep of [false, true, true]) {
        const [all, few] = [many(72 * 64, () => some(256)), many(80 * 64, i => one([i & 7, 9, 10]))];
        single(72, 64, all, { data: lzw(all, 8, { keep }) });
        single(80, 64, few, { bits: 4, data: lzw(few, 4, { keep, cut: 90 }) });
    }
    for (let bits = 1; bits <= 8; bits++)
        for (const count of [9, 99, 999, ...bits === 2 || bits === 8 ? [6000] : []]) {
            const [data, indices] = randomCodes(bits, count), w = Math.min(99, indices.length), h = Math.floor(indices.length / w);
            single(w, h, indices.slice(0, w * h), { bits, data, odd: bits === 1 ? ["size 1"] : [] });
        }
    // The longest strings
    single(100, 64, Array(6400).fill(5));
    for (let h = 1; h < 20; h++) single(3, h, many(3 * h, () => some(256)), { interlaced: true });
    // The last code ends exactly with the last byte, and nothing follows it.
    single(2, 1, [1, 2], { bits: 3, data: lzw([1, 2], 3, { start: false, end: false }), odd: ["no end"] });
    // Codes start with 2 bits, and get more after the first one.
    for (let n = 1; n < 12; n++) single(n, 1, many(n, () => some(2)), { bits: 1, odd: ["size 1"] });

    // Files with 2 × 1 pixels, one for each habit. Where there are three images, the first pixel shows it after the last one.
    const pixels = (...indices) => image([0, 0, 2, 1], lzw(indices, 2)), last = [control(1, 0), pixels(0, 3)], end = step([0, 3], { clear: 0, time: 0 });
    add(gif(2, 1, [pixels(0, 1)]), 2, 1, [{ ...step([0, 1]), pixels: Buffer.of(0, 0, 0, 255, 255, 255, 255, 255) }], "no table");
    const two = (blocks, steps, ...odd) => add(gif(2, 1, blocks, { colors }), 2, 1, steps, ...odd), now = { clear: 0, time: 0 };
    two([image([0, 0, 1, 1], lzw([1], 2))], [step([1], { w: 1 })], "start", "opaque");
    two([empty, pixels(1, 2)], [step([1, 2])], "no blocks");
    two([pixels(1, 2), pixels(3, 3)], [step([1, 2]), step([3, 3])], "joined");
    two([pixels(1, 2), control(4), pixels(3, 3), ...last], [step([1, 2]), step([3, 3], { after: "restore", time: 0 }), end], "method 4");
    two([control(1, 0), pixels(0, 2), control(5), pixels(3, 3), ...last], [step([0, 2], now), step([3, 3], { time: 0 }), end]);
    two([control(2, 0), pixels(0, 2), control(0, 0), pixels(3, 0), ...last], [step([0, 2], { ...now, after: "clear" }), step([3, 0], now), end]);
    two([control(1, 0), pixels(0, 2), control(2), pixels(3, 3), ...last], [step([0, 2], now), step([3, 3], { after: "clear", time: 0 }), end], "background");
    two([pixels(1, 2), control(2, 0), image([0, 0, 0, 0], lzw([], 2)), ...last], [step([1, 2]), step([0], { ...now, w: 1 }), end], "empty");
    two([pixels(1, 2), control(1, 3), text, pixels(2, 3)], [step([1, 2]), step([2, 3])], "text");

    // The canvas is saved twice. Between that, only one image changes its last row.
    const place = (x, y, w, h, index) => image([x, y, w, h], lzw(Array(w * h).fill(index), 2)), at = (x, y, w, h, index, after) => ({ ...step(Array(w * h).fill(index), { w, h, after, time: 0 }), place: [x, y, w, h] });
    const saves = [[0, 0, 4, 4, 1, 1], [0, 0, 1, 1, 2, 3], [0, 1, 4, 3, 3, 1], [1, 3, 2, 1, 2, 3], [0, 0, 1, 1, 1, 1]];
    add(gif(4, 4, saves.flatMap(([x, y, w, h, index, method]) => [control(method), place(x, y, w, h, index)]), { colors }), 4, 4,
        saves.map(([x, y, w, h, index, method]) => at(x, y, w, h, index, method === 3 ? "restore" : "keep")));
    // The second image has no table, and only two of our own colors. The others are transparent, but the first image has them.
    const local = [[9, 9, 9], [255, 255, 255], [255, 0, 0], [0, 0, 255]];
    add(gif(2, 1, [image([0, 0, 2, 1], lzw([3, 3], 2), { colors: local }), control(1, 0), pixels(1, 2)]), 2, 1,
        [{ ...step([3, 3]), pixels: shades([3, 3], local) }, { ...step([1, 2], { time: 0 }), pixels: Buffer.of(255, 255, 255, 255, 0, 0, 0, 0) }], "no table", "no color");
    return cases;
}

// Files of other programs. Only decoders say what they show.
const encodedFiles = () => each(many(60, i => i), async i => {
    const w = between(1, 40), h = between(1, 40), count = one([1, 1, 3]), step = one([1, 16, 64]), rgb = noise(3 * w * h * count).map(v => v - v % step);
    if (i % 3 === 0) return encoded({ w, h, rgb }, "gif", one(["rgb8", "bgr8", "gray", "pal8"]), "gif");
    const raw = Buffer.concat(many(w * h * count, i => Buffer.concat([rgb.subarray(3 * i, 3 * i + 3), Buffer.of(some(9) ? 255 : 0)])));
    return sharp(raw, { raw: { width: w, height: h * count, channels: 4, pageHeight: h } })
        .gif({ progressive: i % 2 > 0, colours: one([2, 3, 16, 200, 256]), delay: one([20, 100, 250]), loop: one([0, 1, 3]) }).toBuffer();
});

// Files that break a rule, with its text
function broken() {
    const colors = [[9, 9, 9], [255, 0, 0]], good = lzw([0, 1], 2), files = [];
    const add = (rule, ...list) => files.push(...list.map(file => [rule, file]));
    const image2 = (data = good, { x = 0, w = 2, ...rest } = {}) => image([x, 0, w, 1], data, rest), simple = (blocks, options) => gif(2, 1, blocks, { colors, ...options });

    // The kind of a file comes from its first bytes.
    add("TIFF, AVIF, HEIC and SVG files", simple([image2()], { version: "GIF88a" }));
    add("the logical screen has a width and a height", ...[[0, 0], [0, 1], [2, 0]].map(([w, h]) => gif(w, h, [image([0, 0, w, h], Buffer.alloc(0))], { colors })));
    add("each block is an image, an extension or the trailer", simple([image2(), Buffer.alloc(1)]), simple([Buffer.alloc(2), image2()]));
    add("a graphic control extension has one sub-block", simple([extension(0xf9), image2()]), simple([extension(0xf9, Buffer.alloc(4), Buffer.alloc(4)), image2()]));
    add("a graphic control extension has four bytes", ...[1, 3, 5].map(size => simple([extension(0xf9, Buffer.alloc(size)), image2()])));
    add("a graphic has at most one graphic control extension", simple([control(1), control(2), image2()]));
    add("each image fits on the logical screen", simple([image2(good, { x: 1 })]), simple([image2(), image2(lzw([0, 0, 0], 2), { w: 3 })]));
    add("the LZW code size is from 1 to 8", ...[0, 9, 12].map(bits => simple([image2(pack([[1 << bits, bits + 1], [0, bits + 1], [0, bits + 1]]), { bits })])));
    add("each LZW code is in the table", simple([image2(pack([[4, 3], [6, 3]]))]), simple([image2(pack([[4, 3], [1, 3], [7, 3]]))]));
    add("each index has a color", simple([image2(lzw([0, 2], 2))]), gif(2, 1, [image2(lzw([0, 4], 3), { bits: 3, colors: many(4, i => [0, 0, i]) })]));
    add("there is an index for each pixel", simple([image2(lzw([0], 2))]), simple([image2(lzw([0], 2, { end: false }))]), simple([image2(Buffer.alloc(0))]),
        gif(65535, 65535, [image([0, 0, 65535, 65535], good)], { colors }));
    add("GIF without an image", simple([]), simple([control(), text]));
    add("nothing is missing at the end", simple([image2()], { end: "" }));
    return files;
}

function changed(data) {
    const at = some(data.length), n = one([1, 1, 2, 9]), before = data.subarray(0, at), rest = data.subarray(at + n);
    return Buffer.concat(one([
        () => [before, Buffer.of(data[at] ^ 1 << some(8)), data.subarray(at + 1)],
        () => [before, noise(n), rest], () => [before, noise(n), data.subarray(at)], () => [before, rest], () => [before],
    ])());
}

/* ---- Comparisons ---- */

// What the screen shows after each step
function shown({ w, h, steps }) {
    let screen = Buffer.alloc(4 * w * h);
    return steps.map(({ place: [left, top, across, down], after, pixels }) => {
        const before = screen, now = Buffer.from(screen);
        const each = run => many(across * down, i => run(4 * ((top + Math.floor(i / across)) * w + left + i % across), 4 * i));
        each((at, from) => { if (pixels[from + 3]) pixels.copy(now, at, from, from + 4); });
        screen = after === "restore" ? before : Buffer.from(now);
        if (after === "clear") each(at => screen.fill(0, at, at + 4));
        return now;
    });
}

// What the definition says: a movie, or the reason why there is none
const movies = async files => (await defined(files)).map((movie, i) => {
    if (!movie.steps) return reason(movie);
    const { w, h, sound, cover, plays, steps } = movie;
    check(sound && !cover && steps.every(({ front }) => front), "the description of a file isn't complete", files[i]);
    return { data: files[i], w, h, plays, steps: steps.map(({ place, after, time, pixels }) => ({ place, after, time, pixels: Buffer.from(pixels.pixels) })) };
});

const right = (found, movie) => !!found?.screens && alike(found.screens, shown(movie));
// An animation also has the same times, and plays as often.
const timed = most => (found, movie) => right(found, movie) && (movie.steps.length === 1 ||
    String(found.times) === String(movie.steps.map(({ time }) => time)) && found.plays === Math.min(movie.plays ?? 0, most));
const readers = {
    ffmpeg: [async files => (await ffmpeg(files, "gif")).map(pictures => pictures && { screens: pictures.map(({ pixels }) => pixels) }), right],
    sharp: [bySharp, timed(Infinity)],
    // Our WebP files play at most 65,535 times.
    "our package": [oursMoving, (result, movie) => {
        const found = forEachFrame(result, movie.steps.map(({ time }) => time));
        return timed(65535)(found, movie) && found.frames === movie.steps.length;
    }],
};

// The definition shows what the writer says. Other programs do it, too, if none of their habits matter, and each of these
// matters for some file.
async function compareWritten() {
    const written = [...many(500, randomCase), ...chosen()], found = await movies(written.map(({ data }) => data));
    const same = (a, b) => ["w", "h", "plays"].every(key => a[key] === b[key]) && a.steps?.length === b.steps.length && a.steps.every((step, i) =>
        ["place", "after", "time"].every(key => String(step[key]) === String(b.steps[i][key])) && step.pixels.equals(b.steps[i].pixels));
    written.forEach((movie, i) => check(same(found[i], movie), `the definition says ${typeof found[i] === "string" ? found[i] : "something else"}`, movie.data));
    console.log(`the definition reads ${written.length} files as they were written`);
    for (const [name, [read, agrees]] of Object.entries(readers)) {
        const own = Object.keys(habits[name]), matter = ({ odd }) => own.filter(habit => odd.has(habit)), usual = written.filter(movie => !matter(movie).length);
        const screens = await read(usual.map(({ data }) => data));
        usual.forEach((movie, i) => check(agrees(screens[i], movie), `${name} shows something else (${[...movie.odd].sort()})`, movie.data));
        console.log(`${name} shows ${usual.length} files in the same way`);
        for (const habit of own) {
            const few = written.filter(movie => String(matter(movie)) === habit).slice(-8), others = await read(few.map(({ data }) => data));
            const differ = few.filter((movie, i) => !agrees(others[i], movie)).length;
            check(differ, `${name} has no habit any more: ${habits[name][habit]}`);
            console.log(`  ${differ} of ${few.length} differ, because ${habits[name][habit]}`);
        }
    }
}

async function compareEncoded() {
    const files = await encodedFiles(), found = await movies(files);
    found.forEach((movie, i) => check(typeof movie !== "string", `the definition says about a file of another program: ${movie}`, files[i]));
    for (const [name, [read, agrees]] of Object.entries(readers)) {
        const screens = await read(files);
        found.forEach((movie, i) => check(typeof movie === "string" || (name !== "our package" && clearsToColor(files[i])) || agrees(screens[i], movie), `${name} shows something else in a file of another program`, files[i]));
    }
    console.log(`${files.length} files of ffmpeg and sharp show the same`);
}

async function compareBroken() {
    const all = broken(), kinds = all.map(([rule]) => rule), files = all.map(([, file]) => file);
    (await defined(files)).forEach((movie, i) => check(reason(movie) === kinds[i], `the definition says ${reason(movie)}, but the file breaks: ${kinds[i]}`, files[i]));
    console.log(`${files.length} files break a single rule. How many of them do programs read?`);
    const strict = await each(files, async file => (await ffmpeg([file], "gif", true))[0]?.[0]);
    table(kinds, { ffmpeg: strict, sharp: await bySharp(files), "our package": await oursMoving(files) });

    // Each part of a file ends too early.
    let whole;
    do whole = randomCase(); while (whole.steps.length < 3 || whole.data.at(-1) !== 59);
    const sizes = many(whole.data.length - 6, i => i + 6);
    (await defined(sizes.map(size => whole.data.subarray(0, size)))).forEach((movie, i) =>
        check(reason(movie) === "nothing is missing at the end", `the definition says ${reason(movie)} about the first ${sizes[i]} bytes`, whole.data));
}

// After random changes, a file is damaged, or our package still shows the right pictures. The definition has no limits, so
// this leaves out screens that take too much memory here.
async function compareChanged() {
    const files = many(1500, () => changed(randomCase().data)).filter(data => data.length < 10 || !data[7] && !data[9]), found = await movies(files), own = await oursMoving(files);
    const [, agrees] = readers["our package"], valid = found.map((movie, i) => typeof movie === "string" || (check(agrees(own[i], movie), "our package shows something else after a change", files[i]), false));
    console.log(`${files.length} files have random changes. ${valid.filter(v => !v).length} of them are valid, and our package shows these in the same way. How many does it read?`);
    table(found.map(movie => typeof movie === "string" ? movie : "valid"), { "our package": own });
}

/* ---- Places ----
 * The proofs of our reader have the programs of native/proofs/Spec/GifPlaces.lean. After each block of a file, the ones in
 * Lean and in C have to know the same (native/proofs/memory/gif.h). The first ones have to show what the
 * definition says, and our reader what the others say. */

function comparePlaces() {
    const files = [...many(800, randomCase), ...chosen().filter(({ w, h }) => w * h < 1000)].map(({ data }) => data);
    files.push(...broken().map(([, file]) => file), ...many(800, () => changed(randomCase().data)));
    const folder = mkdtempSync(join(tmpdir(), "kotsubu-")), ends = { valid: 0, damaged: 0 };
    let blocks = 0;
    try {
        for (let i = 0; i < files.length; i += 50) {
            const names = files.slice(i, i + 50).map((file, k) => join(folder, String(k)));
            names.forEach((name, k) => writeFileSync(name, files[i + k]));
            const place = [some(9), some(9), some(200)].map(String);
            const [ours, defined] = [["node", build + "readers/gif.cjs"], [build + "native/lake/bin/show", "--gif"]].map(([file, first]) =>
                execFileSync(file, [first, ...place, ...names], { encoding: "utf8", maxBuffer: 1 << 28 }).trimEnd().split("\n\n"));
            names.forEach((_, k) => {
                const a = ours[k].split("\n"), b = defined[k].split("\n"), valid = b.at(-1).startsWith("valid");
                if (valid) b.pop();
                ends[valid ? "valid" : "damaged"]++;
                blocks += a.length;
                const at = b.findIndex((line, j) => line !== a[j]);
                check(at < 0 && a.length === b.length, `the programs differ: ${a[at]} in C, ${b[at]} in Lean`, files[i + k]);
            });
        }
    } finally {
        rmSync(folder, { recursive: true });
    }
    check(ends.valid > 800 && ends.damaged > 300, "there aren't enough files of each kind");
    console.log(`both programs know the same after ${blocks} steps in ${files.length} files. ${ends.valid} are valid.`);
}

await compareWritten();
await compareEncoded();
await compareBroken();
await compareChanged();
comparePlaces();
finish();
