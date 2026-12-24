// Does native/proofs/Spec/Bmp.lean say the same about BMP files as other programs?
//
// Files come from a writer here, which also says what they show, and from the encoder of ffmpeg. The reader
// of ffmpeg and our package have to show the same as the definition. Other files break a single rule, or
// have random changes.
import { check, defined, distances, each, encoded, ffmpeg, finish, light, nearest, ours, reason, reasons, right, table } from "./programs.mjs";
import { chance } from "./sources.mjs";

const { some, one } = chance(89);
const often = percent => some(100) < percent;
const between = (from, to) => from + some(to - from + 1);
const many = (n, make) => Array.from({ length: n }, make);
const noise = n => Buffer.from(many(n, () => some(256)));

// What ffmpeg does in its own way. Its pictures only count for files without any of this. Each habit has to
// matter for some file, or it doesn't belong here.
const habits = {
    "masks": "only the most usual masks are known",
    "alpha with 16 bits": "an alpha mask doesn't count",
    "4 bits": "the largest number of a channel with 4 bits is 240",
    "no alpha": "if all pixels have an alpha of 0, they are opaque",
    "fourth byte": "with 32 bits and BI_RGB, the fourth byte is alpha",
    "Windows CE": "BI_ALPHABITFIELDS isn't known",
    "header 52": "headers with 52 bytes aren't known",
    "file size": "bfSize has to be larger than bfOffBits",
    "padding": "if bytes at the end of the last row are missing, all rows have none",
    "short table": "the table has to be complete, or has 3 bytes for each color",
    "small core table": "the table of a BITMAPCOREHEADER has 4 bytes for each color if there is room for them",
    "index": "colors behind the table are transparent",
    "holes": "pixels without a code have the first color",
    "long": "indices behind the end of a row are an error, or belong to the next one",
};

/* ---- Write files ---- */

const u16 = (...values) => Buffer.from(Uint16Array.from(values).buffer);
const u32 = (...values) => Buffer.from(Uint32Array.from(values).buffer);

// Numbers with so many bits, row by row. Each row fills a multiple of four bytes, maybe without the last one.
function rows(w, h, bits, numbers, down = false, whole = true) {
    const size = w * bits + 7 >> 3, line = size + 3 & ~3, data = Buffer.alloc(line * h);
    numbers.forEach((number, i) => {
        const x = i % w * bits, y = Math.floor(i / w), at = (down ? y : h - 1 - y) * line + (x >> 3);
        if (bits < 8) data[at] |= number << 8 - bits - (x & 7);
        else data.writeUIntLE(number, at, bits / 8);
    });
    return whole ? data : data.subarray(0, line * (h - 1) + size);
}

// A file with everything in its usual place
function bmp(w, h, bits, pixels, { size = 40, compression = 0, masks = [], colors = [], used = 0, down = false, planes = 1, gap = 0, junk = 0, start, fileSize } = {}) {
    const known = Buffer.concat(size === 12 ? [u32(size), u16(w, h, planes, bits)]
        : [u32(size, w, down ? -h : h), u16(planes, bits), u32(compression, junk, junk, junk, used, junk, ...masks)]);
    const header = Buffer.concat([known, Buffer.alloc(Math.max(0, size - known.length), junk),
        ...colors.map(([r, g, b]) => Buffer.from([b, g, r, junk].slice(0, size > 12 ? 4 : 3))), Buffer.alloc(gap)]);
    return Buffer.concat([Buffer.from("BM"), u32(fileSize ?? 14 + header.length + pixels.length, junk, start ?? 14 + header.length), header, pixels]);
}

/* ---- Random files ----
 * A case has a file, its size, the light of its pixels, and the habits of ffmpeg that may matter. */

const sizes = [40, 40, 52, 56, 108, 124], black = [0, 0, 0, 255];
const usual = {
    16: [[0xf800, 0x7e0, 0x1f], [0x7c00, 0x3e0, 0x1f]],
    32: [[0xff0000, 0xff00, 0xff], [0xff000000, 0xff0000, 0xff00], [0xff, 0xff00, 0xff0000]],
};

// Noise, or runs
function numbers(count, known) {
    const all = [], runs = often(50);
    while (all.length < count) all.push(...Array(runs ? between(1, 40) : 1).fill(one(known)));
    return all.slice(0, count);
}

// Codes of "Bitmap Compression", and the index of each pixel, from the lowest row to the highest one. Some have no code.
function codes(w, h, bits, known, odd) {
    const data = [], found = Array(w * h).fill(null), simple = often(40);
    const pack = values => bits === 8 ? values : many(values.length >> 1, (_, i) => values[2 * i] << 4 | values[2 * i + 1]);
    for (let x = 0, y = 0; y < h;) {
        const left = w - x, last = y === h - 1;
        if (!left || !simple && often(5)) {
            const stop = last ? often(80) : !simple && often(5);
            if (left || stop && !last) odd.add("holes");
            if (last && !left && often(10)) break;     // The file ends with the last pixel.
            data.push(0, stop ? 1 : 0);
            [x, y] = [0, stop ? h : y + 1];
        } else if (!simple && often(5)) {
            odd.add("holes");
            const right = between(0, Math.min(left, 255)), up = between(0, h - y);
            data.push(0, 2, right, up);
            [x, y] = [x + right, y + up];
        } else {
            const count = between(1, !simple && often(10) ? 255 : Math.min(left, 255)), absolute = count > 2 && often(40);
            let values = many(absolute ? count : 8 / bits, () => one(known));
            if (absolute) {
                const stored = pack([...values, 0]).slice(0, count * bits + 7 >> 3);
                data.push(0, count, ...stored, ...Array(stored.length % 2).fill(0));
            } else {
                data.push(count, ...pack(values));
                values = many(count, (_, i) => values[i % values.length]);
            }
            if (count > left) odd.add("long");
            values.slice(0, left).forEach((value, i) => { found[y * w + x + i] = value; });
            x = Math.min(w, x + count);
        }
    }
    return [Buffer.from(data), found];
}

// A file with random numbers in the fields that don't matter
function complete(w, h, bits, pixels, odd, options) {
    const fileSize = one([undefined, undefined, undefined, undefined, 0, 14 + options.size, 2 ** 32 - 1]);
    if (fileSize === 0) odd.add("file size");
    if (options.size === 52) odd.add("header 52");
    return bmp(w, h, bits, pixels, { gap: one([0, 0, 1, 2, 30]), junk: one([0, 0, 255, 12345]), fileSize, ...options });
}

// 1, 4 or 8 bits for the index of a color
function indexed() {
    const w = between(1, 32), h = between(1, 20), bits = one([1, 4, 8]), size = one([12, ...sizes]), odd = new Set();
    const most = 1 << bits, count = often(40) ? most : between(1, most), colors = many(count, () => [...noise(3)]);
    let used = 0;
    if (size > 12 && count < most) {
        used = often(80) ? count : 0;
        if (!used) odd.add("short table");
    } else if (size > 12 && often(30)) used = one([most, most + 5, 2 ** 32 - 1]);
    const known = many(count, (_, i) => i);
    if (count < most && often(10)) {
        odd.add("index");
        known.push(between(count, most - 1));
    }
    const compression = bits > 1 && size > 12 && often(60) ? { 4: 2, 8: 1 }[bits] : 0, down = size > 12 && !compression && often(30);
    let pixels, found;
    if (compression) {
        [pixels, found] = codes(w, h, bits, known, odd);
        found = many(w * h, (_, i) => found[(h - 1 - Math.floor(i / w)) * w + i % w]);
    } else {
        found = numbers(w * h, known);
        pixels = rows(w, h, bits, found, down, often(80));
        if (pixels.length % 4) odd.add("padding");
    }
    const data = complete(w, h, bits, pixels, odd, { size, compression, colors, used, down });
    const room = data.readUInt32LE(10) - 14 - size;
    if (size === 12 && room >= 4 * Math.min(256, Math.floor(room / 3))) odd.add("small core table");
    return { data, w, h, pixels: found.map(i => i === null || i >= count ? black : [...colors[i], 255]), odd };
}

// The bits under a mask, as a part of their largest number
const share = (pixel, mask) => ((pixel & mask) >>> 0) * 255 / mask;

// Red, green, blue and alpha, which may have no bits
function randomMasks(bits, four) {
    if (often(60)) {
        const masks = one(usual[bits]);
        return [...masks, four && often(50) ? (2 ** bits - 1 ^ masks[0] ^ masks[1] ^ masks[2]) >>> 0 : 0];
    }
    const cuts = many(bits + 1, (_, i) => i);
    while (cuts.length > 5) cuts.splice(some(cuts.length), 1);
    const masks = many(4, (_, i) => 2 ** cuts[i + 1] - 2 ** cuts[i]).map(mask => [some(1000), mask]).sort((a, b) => a[0] - b[0]).map(pair => pair[1]);
    return [...masks.slice(0, 3), four && often(70) ? masks[3] : 0];
}

// 16, 24 or 32 bits with the values of a color
function direct() {
    const w = between(1, 20), h = between(1, 20), bits = one([16, 24, 32]), size = one(bits === 24 ? [12, ...sizes] : sizes), odd = new Set();
    const compression = bits === 24 || often(30) ? 0 : often(15) ? 6 : 3;
    let masks = bits === 16 ? [0x7c00, 0x3e0, 0x1f, 0] : [0xff0000, 0xff00, 0xff, 0];
    let given = [...masks.slice(0, 3), one([0, 0xff000000])].slice(0, size <= 40 ? 0 : size === 52 ? 3 : 4);
    if (compression) {
        const four = compression === 6 || size >= 56;
        masks = randomMasks(bits, four);
        given = masks.slice(0, four ? 4 : 3);
        // Pixels don't have these bits.
        if (four && !masks[3] && bits === 16 && often(30)) given[3] = 0xff000000;
        if (masks[3] && bits === 16) odd.add("alpha with 16 bits");
        if (!usual[bits].some(known => known.every((mask, i) => mask === masks[i]))) odd.add("masks");
        if (compression === 6) odd.add("Windows CE");
    } else if (bits === 32) odd.add("fourth byte");
    const all = numbers(w * h, many(one([1, 9, 99]), () => some(2 ** bits))), down = size > 12 && often(30), pixels = rows(w, h, bits, all, down, often(80));
    if (masks[3] && !all.some(pixel => pixel & masks[3])) odd.add("no alpha");
    if (pixels.length % 4) odd.add("padding");
    return { data: complete(w, h, bits, pixels, odd, { size, compression, masks: given, down }), w, h, odd, pixels: all.map(pixel => {
        const alpha = masks[3] ? share(pixel, masks[3]) : 255;
        return [...masks.slice(0, 3).map(mask => share(pixel, mask) * alpha / 255), alpha];
    }) };
}

// Files for features that are rare
function chosen() {
    const colors = many(16, (_, i) => [17 * i, 0, 255 - 17 * i]), c = colors.map(color => [...color, 255]), all = many(16, (_, i) => i), four = { size: 40, compression: 1, colors: colors.slice(0, 4), used: 4 };
    const file = (w, h, data, pixels, ...odd) => ({ w, h, data, pixels, odd: new Set(odd) });
    const run = (w, h, bytes, more) => bmp(w, h, 8, Buffer.from(bytes), { ...four, ...more });
    return [
        // 4 × 4 pixels with 16 colors, and the pixels start right behind these
        file(4, 4, bmp(4, 4, 8, rows(4, 4, 8, all), { size: 12, colors }), c),
        file(4, 4, bmp(4, 4, 8, rows(4, 4, 8, all), { colors }), c, "short table"),
        file(8, 1, bmp(8, 1, 4, rows(8, 1, 4, [0, 1, 2, 3, 0, 1, 2, 3]), { size: 12, colors: colors.slice(0, 3) }), [c[0], c[1], c[2], black, c[0], c[1], c[2], black], "index"),
        // Two colors, and room for 4 bytes for each of them
        file(2, 1, bmp(2, 1, 1, rows(2, 1, 1, [0, 1]), { size: 12, colors: colors.slice(0, 2), gap: 2 }), [c[0], c[1]], "small core table"),
        // The last row ends early.
        file(1, 2, bmp(1, 2, 24, Buffer.from([1, 0, 0, 0, 2, 0, 0])), [[0, 0, 2, 255], [0, 0, 1, 255]], "padding"),
        // A pixel without a code, and absolute mode at an odd place
        file(2, 1, run(2, 1, [1, 1, 0, 1]), [c[1], black], "holes"),
        file(3, 2, run(3, 2, [0, 3, 1, 2, 3, 0, 0, 0, 3, 1, 0, 1], { gap: 1 }), [c[1], c[1], c[1], c[1], c[2], c[3]]),
        // More indices than the row has left
        file(2, 2, run(2, 2, [0, 4, 1, 2, 3, 3, 0, 0, 2, 1, 0, 1]), [c[1], c[1], c[1], c[2]], "long"),
        // The picture ends if a delta goes behind its top.
        file(2, 2, run(2, 2, [2, 1, 0, 2, 0, 3, 2, 2, 0, 1]), [black, black, c[1], c[1]], "holes"),
        // Masks for alpha
        file(2, 1, bmp(2, 1, 32, u32(0x123456, 0xff), { size: 124, compression: 3, masks: [0xff0000, 0xff00, 0xff, 0xff000000] }), [[0, 0, 0, 0], [0, 0, 0, 0]], "no alpha"),
        file(2, 1, bmp(2, 1, 16, u16(0xfc00, 0x7c00), { size: 56, compression: 3, masks: [0x7c00, 0x3e0, 0x1f, 0x8000] }), [[255, 0, 0, 255], [0, 0, 0, 0]], "alpha with 16 bits"),
        // 4 bits for each color
        file(4, 1, bmp(4, 1, 16, u16(0x123, 0xf0f, 0xfff, 0), { compression: 3, masks: [0xf00, 0xf0, 0xf] }), [[17, 34, 51, 255], [255, 0, 255, 255], [255, 255, 255, 255], black], "4 bits"),
    ];
}

// Files that break a rule or have a kind that isn't read, with its text
function broken() {
    const pixels = Buffer.alloc(12), colors = [[0, 0, 0], [255, 0, 0]], two = { colors, used: 2 }, files = [];
    const add = (rule, ...list) => files.push(...list.map(file => [rule, file]));
    const odd = (options, bits = 24, w = 1, h = 1) => bmp(w, h, bits, pixels, options);
    const runs = (w, h, bytes, bits = 8, more = {}) => bmp(w, h, bits, Buffer.from(bytes), { compression: bits === 8 ? 1 : 2, ...two, ...more });
    add("BMP from OS/2 2.x", ...[16, 20, 64].map(size => odd({ size })));
    add("BMP with JPEG, PNG or RLE24 data", odd({ compression: 4 }), odd({ compression: 5 }));
    add("the header has one of the known sizes", ...[0, 11, 66, 128].map(size => odd({ size })));
    add("there is one plane", odd({ planes: 0 }), odd({ planes: 2 }));
    add("the picture has a width and a height", odd({}, 24, 0, 1), odd({}, 24, 1, 0), odd({}, 24, -1, 1));
    add("BMP from Windows CE with 2 bits for each pixel", odd({ colors }, 2));
    add("the compression allows this number of bits", ...[[0, 0], [5, 0], [2, 3], [64, 0], [4, 1], [8, 2], [8, 3], [24, 3], [24, 7]]
        .map(([bits, compression]) => odd({ compression, masks: [1, 2, 4], colors }, bits)), odd({ size: 12 }, 16));
    add("compressed rows go from the bottom to the top", ...[8, 4].map(bits => runs(1, 1, [1, 0, 0, 1], bits, { down: true })));
    add("the bits of a mask follow each other", ...[[5, 8, 16], [1, 2, 0x80000004]].map(masks => odd({ compression: 3, masks }, 32)),
        odd({ size: 124, compression: 3, masks: [1, 2, 4, 0x50] }, 32));
    add("red, green and blue have bits", odd({ compression: 3, masks: [0xff, 0xff00, 0] }, 32), odd({ compression: 3, masks: [0xff0000, 0xff00, 0xff] }, 16));
    add("the pixels are behind the header", odd({ start: 53 }));
    add("the pixels are behind the masks", odd({ compression: 3, masks: usual[32][0], start: 54 }, 32));
    add("there is a color table", odd({ colors, start: 54 }, 8));
    // The last one mustn't take any memory.
    add("nothing is missing at the end", bmp(2, 2, 24, Buffer.alloc(13)), runs(4, 1, [0, 4, 1, 1, 1]), odd({ colors }, 1, 2 ** 31 - 1, 2 ** 31 - 1));
    add("the last row is complete", runs(2, 2, [1, 0]), runs(2, 2, [2, 0, 0, 0, 1, 0]));
    add("a delta stays inside of its row", runs(2, 2, [0, 2, 3, 0, 0, 1]));
    return files;
}

function changed(data) {
    const at = some(data.length), n = one([1, 1, 2, 9]), before = data.subarray(0, at), rest = data.subarray(at + n);
    return Buffer.concat(one([
        () => [before, Buffer.from([data[at] ^ 1 << some(8)]), data.subarray(at + 1)],
        () => [before, noise(n), rest], () => [before, noise(n), data.subarray(at)], () => [before, rest], () => [before],
    ])());
}

/* ---- Comparisons ---- */

const byFfmpeg = async (files, strict) => (await ffmpeg(files, "bmp_pipe", strict)).map(pictures => pictures?.[0] ?? null);

// What the definition says: a picture, or the reason why there is none
const pictures = async files => (await defined(files)).map((movie, i) => {
    if (!movie.steps) return reason(movie);
    const { w, h, sound, cover, plays, steps: [step, ...others] } = movie;
    check(sound && !cover && plays === 1 && !others.length && !step.front && step.after === "keep" && String(step.place) === String([0, 0, w, h]), "a file isn't a still picture", files[i]);
    return { data: files[i], w, h, pixels: light(step) };
});

// The definition shows what the writer says. Other programs do it, too, if none of their habits matter, and each of these
// matters for some file.
async function compareWritten() {
    const written = [...many(900, () => one([indexed, direct])()), ...chosen()], found = await pictures(written.map(({ data }) => data));
    written.forEach(({ data, w, h, pixels }, i) => {
        const same = found[i].w === w && found[i].h === h && pixels.every((light, at) => light.every((v, j) => Math.abs(v - found[i].pixels[at][j]) < 1e-9));
        check(same, `the definition says ${typeof found[i] === "string" ? found[i] : "something else about the pixels"}`, data);
    });
    const plain = written.filter(({ odd }) => !odd.size);
    for (const [name, cases, read, most] of [["ffmpeg", plain, byFfmpeg], ["our package", written, ours, nearest]]) {
        const shown = await read(cases.map(({ data }) => data));
        cases.forEach((picture, i) => check(right(shown[i], picture, most), `${name} shows something else`, picture.data));
        console.log(`${name} shows ${cases.length} files as the definition does, with differences up to ${Math.max(...cases.map((picture, i) => distances(shown[i], picture)?.between ?? 0)).toFixed(3)}`);
    }
    for (const [habit, what] of Object.entries(habits)) {
        const few = written.filter(({ odd }) => odd.size === 1 && odd.has(habit)).slice(-4), shown = await byFfmpeg(few.map(({ data }) => data));
        const differ = few.filter((picture, i) => !right(shown[i], picture)).length;
        check(differ, `ffmpeg has no such habit any more: ${what}`);
        console.log(`  ${differ} of ${few.length} differ: ${what}`);
    }
}

async function compareEncoded() {
    const layouts = many(6, () => ["bgr24", "rgb565le", "rgb555le", "rgb444le", "pal8", "gray", "bgra"]).flat();
    const files = await each(layouts, layout => {
        const w = between(1, 40), h = between(1, 40);
        return encoded({ w, h, rgb: noise(3 * w * h) }, "bmp", layout);
    });
    const found = await pictures(files), [theirs, own] = [await byFfmpeg(files), await ours(files)];
    files.forEach((data, i) => {
        check(typeof found[i] !== "string", `the definition says about a file from ffmpeg: ${found[i]}`, data);
        check(right(own[i], found[i], nearest), "our package shows a file from ffmpeg in another way", data);
        // ffmpeg writes files with these layouts, but reads them with its habits.
        check(["rgb444le", "bgra"].includes(layouts[i]) || right(theirs[i], found[i]), "ffmpeg shows its own file in another way", data);
    });
    console.log(`${files.length} files from the encoder of ffmpeg`);
}

async function compareBroken() {
    const all = broken(), kinds = all.map(([rule]) => rule), files = all.map(([, file]) => file), found = await defined(files), own = await ours(files);
    all.forEach(([rule, data], i) => {
        check(reason(found[i]) === rule, `the definition says ${reason(found[i])}, but the file breaks: ${rule}`, data);
        check(!found[i].unsupported || reasons.includes(own[i].error), `our package says ${own[i].error} about an unsupported kind`, data);
    });
    console.log(`${files.length} files break a single rule. How many of them do programs read?`);
    table(kinds, { ffmpeg: await each(files, async file => (await byFfmpeg([file], true))[0]), "our package": own });

    // Each part of a file ends too early, if there is more missing than the 3 bytes that fill up the last row.
    const whole = bmp(5, 3, 8, rows(5, 3, 8, many(15, (_, i) => i)), { colors: many(256, (_, i) => [i, i, i]) }), sizes = many(whole.length - 2, (_, i) => i + 2);
    (await defined(sizes.map(size => whole.subarray(0, size)))).forEach((movie, i) =>
        check((reason(movie) === "nothing is missing at the end") === sizes[i] < whole.length - 3, `the definition says ${reason(movie)} about the first ${sizes[i]} bytes`, whole));

    // The definition has no limit for sizes. A compressed picture can be huge, because pixels without a code are black.
    for (const [w, h] of [[2049, 2048], [8193, 1], [2 ** 31 - 1, 2 ** 31 - 1]]) {
        const [{ error }] = await ours([bmp(w, h, 8, Buffer.from([0, 1]), { compression: 1, colors: [[0, 0, 0], [0, 0, 0]], used: 2 })]);
        check(error === "LIMIT_EXCEEDED", `our package says ${error} about ${w} × ${h} pixels`);
    }
}

// After random changes, a file is damaged, or our package still shows the right picture. Large pictures are left out,
// because each of their pixels would take long in the definition.
async function compareChanged() {
    const small = data => data.length < 26 || (data[14] === 12 ? !data[19] && !data[21] : !data[19] && !data[20] && !data[21] && ["000000", "ffffff"].includes(data.toString("hex", 23, 26)));
    const files = many(1500, () => changed(one([indexed, direct])().data)).filter(small), found = await pictures(files), own = await ours(files);
    let valid = 0;
    found.forEach((picture, i) => {
        if (typeof picture === "string") return;
        valid++;
        check(right(own[i], picture, nearest), "our package shows something else after a change", files[i]);
    });
    console.log(`${files.length} files have random changes. ${valid} of them are valid, and our package shows these in the same way. How many does it read?`);
    table(found.map(picture => typeof picture === "string" ? picture : "valid"), { "our package": own });
}

await compareWritten();
await compareEncoded();
await compareBroken();
await compareChanged();
finish();
