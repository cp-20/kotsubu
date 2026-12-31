// PNG files: do native/proofs/Spec/Png.lean and the files behind it (Deflate, PngChunks, PngColors, PngPixels, Apng) say the
// same as other decoders and our package?
//
// zlib reads compressed data. sharp has libpng, which only knows still pictures. ffmpeg has a decoder of its own, which
// can't read all animations. Only browsers know everything, so CHROMIUM=PROGRAM adds one (chromium.mjs).
import { readFileSync } from "node:fs";
import { isDeepStrictEqual } from "node:util";
import { constants, deflateRawSync, inflateSync } from "node:zlib";
import { chromium, program } from "./chromium.mjs";
import { bySharp, check, defined, each, exact, ffmpeg, finish, light, lights, near, nearest, oursAsPng, oursMoving, profileOf, reason, right, turned,
    usable } from "./programs.mjs";
import { forEachFrame, many, readPng } from "./sources.mjs";
import { Bits, chunk, codes, colorChunks, compress, decoding, depths, dynamic, exif, expand, fixed, gamma, icc, iccp, iend, ihdr, inflate, looks,
    pack, pair, random, samplesFor, samplesIn, scanlines, split, stored, types, u16, u32, unpack, zlibStream } from "./writers/png.mjs";

const { some, one, between, often, noise } = random;
const bytes = (...values) => Buffer.of(...values), latin = text => Buffer.from(text, "latin1"), nothing = Buffer.alloc(0);

/* ---- What a file has to show ---- */

// Times are whole numbers, or texts like "255/2", as the definition prints them.
const divisor = (a, b) => b ? divisor(b, a % b) : a;
const fraction = (a, b) => b === divisor(a, b) ? a / b : `${a / divisor(a, b)}/${b / divisor(a, b)}`;

// What the definition has to say. A step has its place, light, front, after and time.
const film = (w, h, steps, { plays = 1, orientation = 1, profile = null, cover = false } = {}) =>
    ({ w, h, plays, orientation, profile: profile && [...profile], cover, steps });

// What is different in the description of a file, or nothing
function unlike(movie, want) {
    const parts = ({ steps, ...rest }) => ({ ...rest, places: steps.map(({ place, front, after, time }) => [place, front, after, time]) });
    const [found, wanted] = [movie, want].map(parts), wrong = Object.keys(wanted).filter(key => !isDeepStrictEqual(found[key], wanted[key]));
    if (wrong.length) return wrong.map(key => `another ${key}: ${JSON.stringify(found[key])?.slice(0, 99)}`).join(", ");
    const step = movie.steps.findIndex((s, i) => !near(light(s), want.steps[i].light));
    return step < 0 ? "" : `other pixels in step ${step}`;
}

// The nearest level for each number of a light. Nobody sees the color of a transparent pixel.
const straight = ([r, g, b, a]) => a ? [255 * r / a, 255 * g / a, 255 * b / a, a] : [0, 0, 0, 0];
const level = pixel => straight(pixel).map(v => Math.floor(v + 0.5));

// A color in front of another one, with 8 bits for each number again (`Color.over` in Light.lean)
function over(top, below) {
    const alpha = 255 * top[3], rest = (255 - top[3]) * below[3], both = alpha + rest;
    return alpha ? [...many(3, i => Math.floor((2 * (top[i] * alpha + below[i] * rest) + both) / (2 * both))), Math.floor((2 * both + 255) / 510)] : below;
}

// The light of what somebody sees after each step. A program mixes frames with 8 bits for each number. Only the light of a
// single frame is exact.
function screensOf({ w, h, steps }) {
    const alone = steps.length === 1, screens = [];
    let screen = many(w * h, () => [0, 0, 0, 0]);
    for (const { place: [left, top, across, down], front, after, light } of steps) {
        const before = screen, inside = change => screen.map((pixel, i) => {
            const x = i % w - left, y = Math.floor(i / w) - top;
            return x >= 0 && x < across && y >= 0 && y < down ? change(x + across * y, pixel) : pixel;
        });
        screen = inside((i, below) => alone ? light[i] : front ? over(level(light[i]), below) : level(light[i]));
        screens.push(alone ? screen : lights(screen.flat()));
        if (after !== "keep") screen = after === "restore" ? before : inside(() => [0, 0, 0, 0]);
    }
    return screens;
}

// The same for what the definition says about a file
const read = movie => movie.steps ? { ...movie, steps: movie.steps.map(step => ({ ...step, light: light(step) })) } : movie;

/* ---- Our package ---- */

// How far a time in an APNG file may be off. It has 16 bits, so its unit has to be larger for long times.
const apart = time => [[2 ** 16, 0], [655351, 5], [6553501, 50], [Infinity, 500]].find(([end]) => time < end)[1];

// When each step ends, and the times in whole milliseconds that follow from it
const endsOf = steps => {
    let end = 0;
    return [0, ...steps.map(({ time }) => end += exact(time))];
};
const rounded = ends => ends.slice(1).map((end, i) => Math.min(2 ** 24 - 1, Math.floor(end + 0.5) - Math.floor(ends[i] + 0.5)));

// Are these the times of the frames in whole milliseconds, without adding up what gets lost? Our package counts with parts
// of a millisecond. So it can take another one if a time is almost in the middle between two of them.
function onTime(times, steps, format) {
    const ends = endsOf(steps), unsure = ends.map(end => Math.abs(end % 1 - 0.5) < 0.002);
    return rounded(ends).every((time, i) => Math.abs(times[i] - time) <= (format === "png" && apart(time)) + (unsure[i] || unsure[i + 1]) + 1e-6);
}

// What is wrong with a result, or nothing
function wrong(format, result, want, screens) {
    const { w, h, steps, orientation } = want, found = forEachFrame(result, rounded(endsOf(steps))), [across, down] = orientation > 4 ? [h, w] : [w, h], moving = steps.length > 1;
    if (found.error) return found.error;
    if (found.w !== across || found.h !== down) return `${found.w} x ${found.h} pixels`;
    if (found.screens.length !== steps.length) return `${found.screens.length} frames`;
    if (!isDeepStrictEqual(found.profile, moving && format === "png" ? null : usable(want.profile))) return "another profile";
    if (moving && !onTime(found.times, steps, format)) return "other times";
    if (moving && found.plays !== Math.min(want.plays ?? 0, 2 ** (format === "png" ? 31 : 16) - 1)) return `plays ${found.plays}`;
    const at = screens.findIndex((screen, i) => !right({ ...found, pixels: found.screens[i] }, { w: across, h: down, pixels: turned(screen, w, h, orientation) }, nearest));
    return at < 0 ? "" : `other pixels in frame ${at}`;
}

// What our package makes of each file: a WebP file which sharp reads, and a PNG file which the definition reads
async function byUs(files) {
    const [webp, png] = await Promise.all([oursMoving(files), oursAsPng(files)]), movies = (await defined(png.filter(Buffer.isBuffer))).values();
    const second = png.map(file => file.error ? file : shownBy(read(movies.next().value)));
    return each(webp, async (first, i) => ({ webp: first.error ? first : { ...first, profile: await profileOf(first.file) }, png: second[i] }));
}
function shownBy(movie) {
    if (!movie.steps) return { error: `our PNG file is damaged: ${reason(movie)}` };
    return { ...movie, screens: screensOf(movie).map(screen => screen.flatMap(straight)), times: movie.steps.map(({ time }) => exact(time)), plays: movie.plays ?? 0,
        profile: movie.profile && Buffer.from(movie.profile) };
}

/* ---- The other decoders ---- */

const isMoving = file => file.includes("acTL") && file.indexOf("acTL") < file.indexOf("IDAT"), isDeep = file => file[24] === 16;

// What each program finds in the files that it's asked for: { w, h, screens }, or null for an error. The names are those in
// `readers`.
const programs = {
    sharp: bySharp,
    // Its messages are errors. It keeps 16 bits. A palette gets colors.
    async ffmpeg(files) {
        const run = async (some, demuxer) => (await ffmpeg(some, demuxer, true, file => file[25] !== 3)).values();
        const [still, moving] = [await run(files.filter(file => !isMoving(file)), "png_pipe"), await run(files.filter(isMoving), "apng")];
        return files.map(file => (isMoving(file) ? moving : still).next().value).map(pictures => pictures && { ...pictures[0], screens: pictures.map(({ pixels }) => pixels) });
    },
    ...program && { chromium },
};

// Does a program show what it should? Programs mix colors with formulas of their own, so `soft` animations differ a bit more
// with each frame. A browser multiplies colors with alpha, and rounds twice.
function same(name, found, { file, want, soft }, screens) {
    const n = screens.length, browser = name === "chromium";
    if (found.w !== want.w || found.h !== want.h || found.screens.length !== n) return false;
    if (browser && n > 1) {
        const times = want.steps.map(({ time }) => Math.floor(exact(time)));
        // It only gives back 24 bits of how often an animation plays.
        if (!isDeepStrictEqual(found.times, times) || Math.abs(found.plays - (want.plays ?? 0)) > found.plays * 1e-7) return false;
    }
    if (n === 1 && !browser) return right({ ...found, pixels: found.screens[0] }, { ...want, pixels: screens[0] }, 1e-6);
    const most = 1.6 * browser + ((browser || n > 1) && isDeep(file)) + (soft ? n : 0) + 1e-6;
    return screens.every((screen, i) => near(lights(found.screens[i]), screen, most));
}

/* ---- Comparisons ---- */

// Valid files with what they show. Our package has to show that, and so do the programs in `readers`, except for those
// in `others`.
async function compareValid(cases) {
    const files = cases.map(({ file }) => file), [movies, own] = await Promise.all([defined(files), byUs(files)]), screens = cases.map(({ want }) => screensOf(want));
    cases.forEach(({ name, file, want }, i) => {
        const said = movies[i].steps ? unlike(movies[i], want) : reason(movies[i]);
        check(!said, `${name}: the definition says ${said}`, file);
        check(!movies[i].steps || movies[i].sound, `${name}: Movie.sound has to be true`, file);
        for (const format of ["webp", "png"]) {
            const fault = wrong(format, own[i][format], want, screens[i]);
            check(!fault, `${name}: our ${format} result has ${fault}`, file);
        }
    });
    const counts = [];
    for (const [who, ask] of Object.entries(programs)) {
        const asked = cases.map((c, i) => [c, screens[i]]).filter(([{ readers }]) => readers.includes(who)), found = await ask(asked.map(([{ file }]) => file));
        asked.forEach(([c, screens], i) => {
            const verdict = !found[i] ? "refused" : same(who, found[i], c, screens) ? "same" : "other";
            check(verdict === (c.others[who] ?? "same"), `${c.name}: ${who} says "${verdict}"`, c.file);
        });
        counts.push(`${who} ${asked.length}`);
    }
    return `${cases.length} files, ${counts.join(", ")}`;
}

// Damaged files with the rule that each one breaks. `readers` read it in spite of that. Our package only has to come to an end.
async function compareDamaged(cases) {
    const files = cases.map(({ file }) => file), [movies] = await Promise.all([defined(files), oursMoving(files)]), found = {};
    // sharp never looks at animations.
    for (const [who, ask] of Object.entries(programs)) found[who] = (await ask(files)).map((picture, i) => picture && !(who === "sharp" && isMoving(files[i])));
    cases.forEach(({ name, file, rule, readers }, i) => {
        const names = Object.keys(found).filter(who => found[who][i]);
        check(movies[i].damaged === rule, `${name}: the definition says ${reason(movies[i]) ?? "nothing"}, and not ${rule}`, file);
        check(isDeepStrictEqual(new Set(names), new Set(readers.filter(who => who in found))), `${name}: is read by ${names.join(", ")}`, file);
    });
}

/* ---- Compressed data ----
 *
 * Each stream is the image data of a file. Its data starts with a 0, which is the filter of a row. */

// The lengths of a code for these symbols, all of which are about the same
function complete(symbols, count) {
    const n = Math.ceil(Math.log2(symbols.length)), sizes = Array(count).fill(0);
    symbols.toSorted((a, b) => a - b).forEach((symbol, i) => { sizes[symbol] = n - (i < 2 ** n - symbols.length); });
    return sizes;
}

const incomplete = { literals: "the codes for literals and lengths are complete", distances: "the codes for distances are complete", lengths: "the codes for lengths of codes are complete" };
const missing = "nothing is missing at the end", twoLengths = "both lengths of a stored block are the same", described = "there are as many lengths as the block says";
const meaning = "only symbols with a meaning are used", noSymbol = "each code belongs to a symbol";

// What zlib never writes: a name, a stream, its data (or what a careless decoder could find), the rule that it breaks, and
// the programs which see that in another way
function streams() {
    const cases = [], add = (name, build, items, { data = nothing, start, rule, others = [], change = stream => stream } = {}) => {
        const bits = new Bits(), found = expand(items, data);
        build(bits);
        cases.push({ name, stream: change(zlibStream(bits.bytes(), found, start)), data: found, rule, others });
    };
    // A block with its own codes, behind a stored one
    const own = (name, items, sizes, { runs, first, data = nothing, ...more } = {}) => add(name, bits => {
        stored(bits, data, false);
        dynamic(bits, items, sizes, { runs, first });
    }, items.filter(item => typeof item === "number" || item[2] < 30), { data, ...more });
    const few = [0, 1, 2, 1, 1, 256], four = complete([0, 1, 2, 256], 257), copying = complete([0, 1, 2, 256, 257], 258), start = bytes(0, 1, 2);
    const plain = bits => fixed(bits, few);

    add("blocks of all kinds", bits => {
        stored(bits, start, false);
        stored(bits, nothing, false);
        fixed(bits, [3, 4, pair(5, 2), 256], false);
        dynamic(bits, [1, 2, 256], [four, [0]], { last: false });
        fixed(bits, [256], false);
        dynamic(bits, [2, pair(3, 1), 256], [copying, [1]]);
    }, [0, 1, 2, 3, 4, pair(5, 2), 1, 2, 2, pair(3, 1)]);
    add("a fourth type of blocks", bits => bits.number(7, 3), few, { rule: "there are three types of blocks" });
    // What follows the last block of a stream is a checksum.
    add("no last block", bits => fixed(bits, few, false), few, { rule: twoLengths });
    add("no end of the block", bits => fixed(bits, few.slice(0, -1)), few, { rule: missing });
    add("wrong length of a stored block", bits => stored(bits, start, true, 1), [...start], { rule: twoLengths });

    const copy = [0, 1, pair(3, 1), 256];
    own("one code for distances", copy, [copying, [1]]);
    own("one code for distances with two bits", copy, [copying, [2]], { rule: incomplete.distances });
    own("no code for distances", few, [four, [0]]);
    own("two incomplete codes for distances", few, [four, [2, 2]], { rule: incomplete.distances });
    own("three codes with one bit for distances", few, [four, [1, 1, 1]], { rule: incomplete.distances });
    own("nothing but an end", [256], [[...Array(256).fill(0), 1], [0]], { data: start });
    own("one literal with two bits", [256], [[...Array(256).fill(0), 2], [0]], { data: start, rule: incomplete.literals });
    // Only one value of the bit has a meaning, and here is the other one.
    add("a literal without a code", bits => {
        dynamic(bits, [], [[...Array(256).fill(0), 1], [0]]);
        bits.code([1, 1]);
        bits.number(0, 40);
    }, [0, 0], { rule: noSymbol });
    add("a distance without a code", bits => {
        dynamic(bits, [0, 1], [copying, [1]]);
        bits.code(codes(copying).get(257));
        bits.code([1, 1]);
        bits.number(0, 40);
    }, [0, 1, 1, 1, 1], { rule: noSymbol });
    // zlib knows 30 codes for distances. The last two of 32 have no meaning.
    own("32 distances, but none for the last two", [0, 1, pair(3, 2), 256], [copying, complete([0, 1, 29], 32)], { others: ["zlib"] });
    own("codes for all 32 distances", [0, 1, pair(3, 2), 256], [copying, Array(32).fill(5)], { others: ["zlib"] });
    own("distance 30 of 32", [0, 1, [257, 0, 30, 0], 256], [copying, Array(32).fill(5)], { rule: meaning });
    own("287 literals and lengths", few, [[...four, ...Array(30).fill(0)], [0]], { rule: "there are at most 286 codes for literals and lengths" });
    own("incomplete codes for literals", [0, 1, 256], [[2, 2, ...Array(254).fill(0), 2], [0]], { rule: incomplete.literals });
    own("too many codes for literals", [0, 1, 256], [[1, 1, ...Array(254).fill(0), 1], [0]], { rule: incomplete.literals });
    own("no code for the end", [0, 1], [complete([0, 1, 2, 3], 257), [0]], { rule: "there is a code for the end of a block" });

    const over = [2, 2, [18, 127], [18, 253 - 138 - 11], 2, [16, 2]];
    own("a repetition over the end of the literals", [0, 1, 255, 256], [complete([0, 1, 255, 256], 257), Array(4).fill(2)], { runs: over });
    own("a repetition of nothing", few, [four, [0]], { runs: [[16, 0], ...over], rule: "there is a length to repeat" });
    own("one length too many", few, [four, Array(3).fill(2)], { runs: over, rule: described });
    // The next bits are another length here.
    own("one length too few", few, [four, Array(5).fill(2)], { runs: over, rule: incomplete.distances });
    own("incomplete codes for lengths", few, [four, [0]], { first: [...Array(13).fill(4), ...Array(5).fill(5), 0], runs: [2, 2, 2], rule: incomplete.lengths });
    own("too many codes for lengths", few, [four, [0]], { first: [...Array(14).fill(4), ...Array(5).fill(5)], rule: incomplete.lengths });

    add("258 with the symbol for 227 to 257", bits => fixed(bits, [0, 7, [284, 31, 0, 0], 256]), [0, 7, [284, 31, 0, 0]]);
    for (const s of [286, 287]) add(`length ${s}`, bits => fixed(bits, [0, 7, [s, 0, 0, 0], 256]), [0, 7, 7, 7, 7], { rule: meaning });
    for (const d of [30, 31]) add(`distance ${d}`, bits => fixed(bits, [0, 7, [257, 0, d, 0], 256]), [0, 7, 7, 7, 7], { rule: meaning });
    add("a distance behind the start", bits => fixed(bits, [0, 7, pair(3, 3), 256]), [0, 7, 0, 0, 7], { rule: "no distance goes back behind the start" });
    const data = Buffer.concat(many(128, () => Buffer.concat([bytes(0), noise(255)]))), back = bits => {
        stored(bits, data, false);
        fixed(bits, [pair(256, 32768), 256]);
    };
    add("the largest distance", back, [pair(256, 32768)], { data });
    add("a distance larger than the window", back, [pair(256, 32768)], { data, start: bytes(0x08, 0x1d) });

    for (const [name, start, rule] of [["method 7", [0x77, 0x07], "the method of compression is deflate"], ["a window of 65536 bytes", [0x88, 0x1c], "the window has at most 32768 bytes"],
        ["a dictionary", [0x78, 0xbb], "a zlib stream doesn't need a dictionary"], ["wrong check bits", [0x78, 0x9d], "the start of a zlib stream is a multiple of 31"]])
        add(name, plain, few, { start: bytes(...start), rule });
    for (const start of [[0x08, 0x1d], [0x18, 0x19], [0x78, 0x01], [0x78, 0x5e], [0x78, 0xda]]) add(`start ${start}`, plain, few, { start: bytes(...start) });
    const cut = n => stream => stream.subarray(0, stream.length - n);
    add("something behind the stream", plain, few, { change: stream => Buffer.concat([stream, latin("abc")]) });
    add("a wrong checksum", plain, few, { rule: "the Adler-32 checksum is right", change: stream => stream.map((v, i) => i === stream.length - 1 ? v ^ 1 : v) });
    add("a checksum with three bytes", plain, few, { rule: missing, change: cut(1) });
    add("no checksum", plain, few, { rule: missing, change: cut(4) });
    add("nothing", plain, few, { rule: missing, change: () => nothing });
    return cases;
}

// A stream with a few wrong bits. The checksum is right. If there is a fault, the data is what a careless decoder could find.
function damagedStream() {
    const most = between(2, 39), data = Buffer.concat([bytes(0), Buffer.from(many(between(10, 199), () => some(most))), noise(5)]);
    const bad = deflateRawSync(Buffer.concat(Array(between(1, 2)).fill(data)), { level: some(10), strategy: one([0, 0, 0, constants.Z_FIXED]), memLevel: 9 });
    for (let times = between(1, 3); times--;) bad[some(Math.min(bad.length, one([8, 30, 300])))] ^= 1 << some(8);
    const { found, size, fault } = inflate(bad), end = fault ? bad.length : size, all = fault && found.length < data.length ? data : found;
    return { name: "a random stream", stream: Buffer.concat([zlibStream(bad.subarray(0, end), all), bad.subarray(end)]), data: all, random: true, fault, others: [] };
}

// The size of a picture with this data: a single row, or some with 256 bytes
const sizeOf = data => data.length > 8192 ? [255, data.length >> 8] : [data.length - 1, 1];
const unzipped = stream => {
    try {
        return inflateSync(stream);
    } catch (error) {
        return error;
    }
};

async function testStreams(count) {
    const cases = [...streams(), ...many(count, damagedStream)].filter(({ data }) => data.length > 1 && !data[0]).map(c => {
        const [w, h] = sizeOf(c.data), values = [...c.data].filter((_, i) => i % (w + 1) && i < (w + 1) * h);
        return { ...c, file: pack([ihdr(w, h, 8, 0), ["IDAT", c.stream], iend]), want: still({ w, h, n: 1, values }, 8, 0) };
    });
    const files = cases.map(({ file }) => file), [movies, own] = await Promise.all([defined(files), byUs(files)]);
    cases.forEach(({ name, file, stream, data, rule, random, fault, others, want }, i) => {
        const broken = random ? fault : rule, movie = movies[i], theirs = unzipped(stream), found = Buffer.isBuffer(theirs);
        const said = movie.steps ? unlike(movie, want) : reason(movie);
        check(random && broken ? said : said === (rule ?? ""), `${name}: the definition says ${said}, and not ${broken}`, file);
        // zlib refuses a header with more than 30 distances.
        check(found === (!broken !== others.includes("zlib")) || random && theirs.message?.startsWith("too many"), `${name}: zlib ${found ? "reads this" : `says ${theirs.message}`}`, file);
        check(!found || theirs.equals(data), `${name}: zlib finds something else`, file);
        // It doesn't matter what our package makes of damaged files.
        for (const format of ["webp", "png"]) {
            const fault = wrong(format, own[i][format], want, screensOf(want));
            check(broken || !fault, `${name}: our ${format} result has ${fault}`, file);
        }
    });
    return `${cases.length} streams, ${cases.filter(({ rule, fault }) => !rule && !fault).length} of them are valid`;
}

/* ---- Still pictures ---- */

const everybody = ["sharp", "ffmpeg", "chromium"];
const still = ({ w, h, ...samples }, depth, kind, look, facts) =>
    film(w, h, [{ place: [0, 0, w, h], light: looks({ w, h, ...samples }, depth, kind, look), front: false, after: "keep", time: 0 }], facts);

// A file with these samples, and what it shows. `front` are chunks in front of the palette, `middle` those between that and
// the picture, and `late` those behind it. `colors` replaces the palette, and with `early` that comes first. `data` makes
// chunks from the rows. `look` is what `looks` has to know in addition.
function picture(samples, depth, kind, options = {}) {
    const { interlaced, hidden, filters, zlib, colors, early, front = [], middle = [], late = [], behind = nothing, look, data = rows => split(compress(rows, zlib), "IDAT"), ...facts } = options;
    const [chosen, known] = colorChunks(samples, kind, hidden), palette = colors ?? chosen, first = early ? [...palette, ...front] : [...front, ...palette];
    const chunks = [ihdr(samples.w, samples.h, depth, kind, interlaced), ...first, ...middle, ...data(scanlines(samples, depth, interlaced, filters)), ...late, iend];
    return { file: Buffer.concat([pack(chunks), behind]), want: still(samples, depth, kind, { ...known, ...look }, facts), readers: everybody, others: {} };
}

// Usual files with all types, depths, passes, filters, and options of zlib
async function testStills() {
    const cases = [], add = (name, kind, depth, { size = many(2, () => between(1, one([4, 8, 19, 39]))), ...options } = {}) => {
        const c = picture(samplesFor(...size, depth, kind), depth, kind, options);
        // This one compares the transparent color with other samples than those in the file.
        if (options.hidden && !kind && depth < 8) c.readers = ["sharp", "chromium"];
        cases.push({ name: `${name}, type ${kind}, depth ${depth}`, ...c });
    };
    for (const kind of types) for (const depth of depths[kind]) for (const interlaced of [false, true]) for (const hidden of kind < 4 ? [false, true] : [false])
        for (let i = 0; i < 3; i++) add(`usual${interlaced ? ", interlaced" : ""}${hidden ? ", tRNS" : ""}`, kind, depth, { interlaced, hidden });
    for (const [kind, depth] of [[0, 1], [0, 8], [2, 8], [2, 16], [3, 4], [4, 8], [6, 8], [6, 16]])
        for (let filter = 0; filter < 5; filter++) add(`filter ${filter}`, kind, depth, { filters: [filter] });
    // Adam7 leaves out some passes here.
    for (let w = 1; w < 10; w++) for (const h of [1, 2, 3, 5, 9]) add(`${w} x ${h}, interlaced`, 2, 8, { interlaced: true, size: [w, h] });
    for (let level = 0; level < 10; level++) for (let strategy = 0; strategy < 5; strategy++)
        add(`level ${level}, strategy ${strategy}`, 6, 8, { size: [33, 21], zlib: { level, strategy, windowBits: between(9, 15) } });
    for (let orientation = 1; orientation < 9; orientation++) for (const big of [true, false]) {
        const tag = ["eXIf", exif(orientation, big)];
        add(`orientation ${orientation} in front of the picture`, 2, 8, { orientation, middle: [tag] });
        add(`orientation ${orientation} behind the picture`, 3, 2, { orientation, late: [tag] });
    }
    return compareValid(cases);
}

// Pictures with noise, plain and interlaced. The samples are below `most`.
const twice = add => (name, kind, depth, { most = 2 ** depth, size: [w, h] = [7, 6], others = {}, ...options } = {}) => {
    for (const interlaced of [false, true]) {
        const n = samplesIn[kind], samples = { w, h, n, values: many(w * h * n, () => some(most)) };
        add({ name: name + (interlaced ? ", interlaced" : ""), ...picture(samples, depth, kind, { interlaced, data: rows => [["IDAT", compress(rows)]], ...options }), others });
    }
};

// Files which break a rule of the document that doesn't matter for a picture, or where it says little
async function testDecisions() {
    const cases = [], add = twice(c => cases.push(c)), text = ["tEXt", latin("Comment\0hello")], refused = { ffmpeg: "refused" };
    add("something behind the end", 2, 8, { behind: latin("more"), others: refused });
    add("a chunk behind the end", 2, 8, { behind: chunk("eXIf", exif(6)), others: refused });
    add("more data in the last IDAT chunk", 2, 8, { data: rows => [["IDAT", Buffer.concat([compress(rows), Buffer.alloc(9)])]] });
    add("another IDAT chunk without a meaning", 2, 8, { late: [["IDAT", latin("rest")]] });
    add("more rows than the header says", 2, 8, { data: rows => [["IDAT", compress(Buffer.concat([rows, rows]))]] });
    add("one more byte than the rows need", 2, 8, { data: rows => [["IDAT", compress(Buffer.concat([rows, bytes(0)]))]] });

    const colors = many(16, () => [...noise(3)]), palette = list => ["PLTE", Buffer.from(list.flat())];
    for (const depth of [1, 2, 4, 8]) {
        const few = colors.slice(0, 2 ** depth / 2);
        add(`indices without a color, depth ${depth}`, 3, depth, { colors: [palette(few)], look: { palette: few }, others: { chromium: "other" } });
    }
    add("more colors than indices", 3, 2, { colors: [palette(colors)], look: { palette: colors } });
    for (const n of [4, 5]) {
        const alphas = many(n, i => 9 + i);
        // libpng forgets colors without an index, and ignores tRNS if it has more values than there are colors then.
        add(`16 colors and ${n} alpha values for 4 indices`, 3, 2,
            { colors: [palette(colors), ["tRNS", Buffer.from(alphas)]], look: { palette: colors, alphas }, others: n > 4 ? { sharp: "other" } : {} });
    }
    add("no alpha values in tRNS", 3, 4, { middle: [["tRNS", nothing]] });
    for (const kind of [4, 6]) add(`tRNS for type ${kind}`, kind, 8, { middle: [["tRNS", Buffer.alloc(6)]] });
    for (const [kind, size] of [[0, 1], [0, 6], [2, 2], [2, 7]]) add(`tRNS with ${size} bytes for type ${kind}`, kind, 8, { middle: [["tRNS", Buffer.alloc(size)]] });
    add("upper bits in tRNS, gray", 0, 8, { middle: [["tRNS", bytes(255, 7)]], most: 16, look: { key: [7] } });
    add("upper bits in tRNS, 2 bits", 0, 2, { middle: [["tRNS", bytes(255, 254)]], look: { key: [2] }, others: { ffmpeg: "other", chromium: "other" } });
    add("upper bits in tRNS, colors", 2, 8, { middle: [["tRNS", bytes(1, 0, 2, 1, 3, 0)]], most: 2, look: { key: [0, 1, 0] } });
    for (const kind of [0, 2, 4, 6]) add(`a palette for type ${kind}`, kind, 8, { middle: [palette(colors)] });
    add("a palette with 7 bytes for type 2", 2, 8, { middle: [["PLTE", Buffer.alloc(7)]] });

    add("unknown chunks", 2, 8, { middle: [["abCd", latin("x")], ["aBCd", nothing], text], late: [["wxYz", latin("y")], text] });
    add("a third letter which isn't a capital one", 2, 8, { middle: [["abcd", latin("x")]], others: { sharp: "refused" } });
    add("known chunks without a meaning for us", 2, 8, { middle: [["cICP", bytes(9, 16, 0, 1)], ["mDCV", Buffer.alloc(24)], ["cLLI", Buffer.alloc(8)], ["cHRM", Buffer.alloc(32)],
        ["sBIT", bytes(5, 6, 5)], ["bKGD", Buffer.alloc(6)], ["pHYs", Buffer.concat([u32(100, 200), bytes(0)])], ["sPLT", Buffer.concat([latin("x\0\x08"), Buffer.alloc(12)])],
        ["tIME", bytes(7, 230, 12, 24, 0, 0, 0)]] });
    for (const name of ["cHRM", "sBIT", "bKGD", "pHYs", "tIME", "zTXt", "iTXt", "hIST", "sPLT", "cICP"])
        add(`damaged ${name} chunks`, 6, 8, { middle: [[name, latin("??")], [name, nothing]], others: name === "sBIT" ? refused : {} });
    add("broken EXIF data", 2, 8, { middle: [["eXIf", latin("MM\0*\0\0\0\x99")]] });
    add("no EXIF data", 2, 8, { middle: [["eXIf", nothing]] });
    add("EXIF data that starts as in JPEG files", 2, 8, { middle: [["eXIf", Buffer.concat([latin("Exif\0\0"), exif(6)])]], orientation: 6 });

    const control = ["fcTL", Buffer.concat([u32(0, 7, 6, 0, 0), u16(1, 10), bytes(0, 0)])];
    add("acTL behind the picture", 2, 8, { middle: [control], late: [["acTL", u32(1, 0)]] });
    add("fcTL and fdAT, but no acTL", 2, 8, { middle: [control], late: [["fdAT", latin("?")], ["fcTL", nothing]] });
    return compareValid(cases);
}

// gAMA, sRGB and iCCP, and which of them counts (4.3). Other decoders leave the colors as they are.
async function testColors() {
    const cases = [], append = twice(c => cases.push({ ...c, readers: [] })), add = (name, kind, depth, front, options) => append(name, kind, depth, { front, size: [8, 8], ...options });
    const odd = gamma(100000), standard = ["sRGB", bytes(0)], rgb = icc(), gray = icc({ space: "GRAY" });
    const look = n => ({ look: { exponent: decoding(n) } }), linear = look(100000);

    for (const kind of types) for (const depth of depths[kind]) for (const n of [35000, 55556, ...depth < 16 ? [100000] : []])
        add(`gAMA ${n} for type ${kind}, depth ${depth}`, kind, depth, [gamma(n)], { hidden: kind < 4, ...look(n) });
    add("dark samples with 16 bits, gAMA 100000", 0, 16, [odd], { most: 512, ...linear });
    for (const n of [0, 1, 999, 1000, 20000, 43181, 43182, 45455, 47847, 47848, 65000, 1e7, 1e7 + 1, 2 ** 31 - 1, 2 ** 31, 2 ** 32 - 1]) add(`gAMA ${n}`, 2, 8, [gamma(n)], look(n));
    for (const n of [43181, 43182, 47727, 47728, 47847, 47848]) add(`gAMA ${n} with 16 bits`, 2, 16, [gamma(n)], look(n));
    // Every sample there is, for the usual gamma, a linear one, and both ends of what we use. The proofs take the reader's
    // table of levels as given, so this has to tell apart all of its entries: none is too close to the middle of two levels.
    for (const depth of [8, 16]) for (const n of [45455, 100000, 1000, 1e7]) {
        const c = { name: `all samples with ${depth} bits, gAMA ${n}`, ...picture({ w: 256, h: 2 ** (depth - 8), n: 1, values: many(2 ** depth, i => i) }, depth, 0, { front: [gamma(n)], ...look(n) }), readers: [] };
        const closest = Math.min(...c.want.steps[0].light.map(([gray]) => Math.abs(gray % 1 - 0.5)));
        check(closest > 2 * (nearest - 0.5), `${c.name}: ${closest} is too close to tell which level is right`);
        cases.push(c);
    }
    for (const size of [0, 3, 5]) add(`gAMA with ${size} bytes`, 2, 8, [["gAMA", bytes(0, 1, 134, 160, 0).subarray(0, size)]]);

    // Without gAMA, sRGB changes nothing. A usual gAMA chunk doesn't, either.
    for (let intent = 0; intent < 4; intent++) add(`sRGB ${intent}`, 2, 8, [["sRGB", bytes(intent)], gamma(45455)]);
    for (const data of [[4], [0, 0], []]) add(`sRGB with the bytes ${data}, and gAMA`, 2, 8, [["sRGB", bytes(...data)], odd], linear);
    for (const kind of types) add(`sRGB and an odd gAMA for type ${kind}`, kind, 8, [standard, odd]);
    add("cICP and gAMA", 2, 8, [["cICP", bytes(1, 13, 0, 1)], odd], linear);

    for (const kind of types) {
        const [fits, other] = kind & 3 ? [rgb, gray] : [gray, rgb], profile = { profile: fits };
        if (kind === 6) [fits, other].reverse();
        add(`a profile for type ${kind}`, kind, 8, [iccp(fits)], profile);
        add(`a profile and gAMA for type ${kind}`, kind, 8, [odd, iccp(fits)], profile);
        add(`a profile that doesn't fit to type ${kind}`, kind, 8, [iccp(other)]);
        add(`a profile that doesn't fit to type ${kind}, and gAMA`, kind, 8, [iccp(other), odd], linear);
        // Without a palette, tRNS may be the first one.
        if (kind < 3) for (const [name, front, options] of [["gAMA", odd, linear], ["sRGB", standard, {}], ["iCCP", iccp(fits), profile]])
            add(`tRNS in front of ${name} for type ${kind}`, kind, 8, [front], { hidden: true, early: true, ...options });
    }
    // Whether the result can keep the profile or not, it takes precedence over gAMA.
    for (const size of [2 ** 18, 2 ** 18 + 4]) {
        const profile = icc({ size });
        add(`a profile of ${size} bytes and gAMA`, 2, 8, [odd, iccp(profile)], { profile });
    }
    const kept = { profile: rgb }, last = change => ({ change: stream => change(Buffer.from(stream)) });
    add("a profile and sRGB", 2, 8, [iccp(rgb), standard], kept);
    add("sRGB and a profile", 2, 8, [standard, iccp(rgb)], kept);
    for (const [name, front] of [["a name of 1 byte", iccp(rgb, { name: "x" })], ["a name of 79 bytes", iccp(rgb, { name: "x".repeat(79) })],
        ["bytes behind a profile", iccp(rgb, last(stream => Buffer.concat([stream, latin("??")])))], ["no checksum for a profile", iccp(rgb, last(stream => stream.subarray(0, -4)))],
        ["a wrong checksum for a profile", iccp(rgb, last(stream => stream.map((v, i) => i === stream.length - 1 ? v ^ 1 : v)))]]) {
        add(name, 2, 8, [front], kept);
        add(`${name}, and gAMA`, 2, 8, [front, odd], kept);
    }
    for (const [name, front] of [["a profile without a name", iccp(rgb, { name: "" })], ["a name of 80 bytes", iccp(rgb, { name: "x".repeat(80) })],
        ["nothing but a name", ["iCCP", latin("x".repeat(9))]], ["a compression method 1 for a profile", iccp(rgb, { method: 1 })], ["a profile without a signature", iccp(icc({ mark: "acsq" }))],
        ...[128, 140].map(size => [`a profile with ${size} bytes`, iccp(Buffer.concat([u32(size), rgb.subarray(4, size)]))])]) {
        add(name, 2, 8, [front]);
        add(`${name}, and gAMA`, 2, 8, [front, odd], linear);
    }
    for (const [name, profile] of [["a profile with version 4", icc({ version: 4 })], ["a profile that links two devices", icc({ kind: "link" })]]) add(name, 2, 8, [iccp(profile)], { profile });
    return compareValid(cases);
}

// Every value of a sample with 16 bits. Our package has to choose the nearest level.
async function testDeep() {
    const cases = [], add = (kind, interlaced, front, exponent) => {
        // The samples of a pixel are different, but each of them has all values.
        const n = samplesIn[kind], samples = { w: 256, h: 256, n, values: many(65536 * n, i => Math.floor(i / n) * [1, 4099, 28657, 40503][i % n] % 65536) };
        cases.push(picture(samples, 16, kind, { interlaced, front, look: { exponent } }));
    };
    for (const kind of [0, 2, 4, 6]) for (const interlaced of [false, true]) add(kind, interlaced);
    // The last one is linear, and most of the others are at the limits of those which count.
    for (const n of [1000, 5500, 43181, 47848, 57000, 1e7, 100000]) add(0, false, [gamma(n)], decoding(n));
    (await oursAsPng(cases.map(({ file }) => file))).forEach((found, i) =>
        check(!found.error && right(readPng(found)[0], { ...cases[i].want, pixels: cases[i].want.steps[0].light }, nearest), `picture ${i} with 16 bits has other levels`));
    return `${cases.length} pictures with all values`;
}

/* ---- Animations ---- */

// An animation with random frames, which share the chunks in `extra`. `soft` is for alpha values which aren't 0 or 255.
// `simple` ones are for ffmpeg: they aren't interlaced, start with the still picture, and leave no place transparent if the type
// has no alpha. `change` can change all chunks.
function animation(name, kind, depth, { soft = false, simple, cover = !simple && often(50), count = between(2, 6), extra = [], look, change, ...facts } = {}) {
    const w = between(1, 12), h = between(1, 10), interlaced = !simple && often(50), filled = simple && kind < 4, n = samplesIn[kind], most = 2 ** depth - 1;
    const samples = (w, h) => {
        const { values, ...size } = samplesFor(w, h, depth, kind);
        return { ...size, values: values.map((v, i) => kind & 4 && !soft && i % n === n - 1 ? v % 2 * most : v) };
    };
    const hidden = kind < 4 && !simple && !extra.length && often(50);
    const [colors, known] = colorChunks(kind === 3 ? { n, values: many(most + 1, i => i) } : samples(3, 3), kind, hidden);
    if (known.alphas && !soft && hidden) {
        known.alphas = known.alphas.map(a => a > 99 ? 255 : 0);
        colors[1][1] = Buffer.from(known.alphas);
    }
    const compressed = samples => compress(scanlines(samples, depth, interlaced)), first = samples(w, h), plays = one([0, 1, 3, 2 ** 31 - 1]);
    const controls = [], steps = [];
    for (let i = 0; i < count; i++) {
        const shared = !i && !cover, [across, down] = shared ? [w, h] : [between(1, w), between(1, h)], [x, y] = [some(w - across + 1), some(h - down + 1)];
        const time = one([0, 1, 7, 65535, between(1, 98)]), unit = one([0, 1, 60, 100, 1000, 65535, between(1, 98)]);
        const after = filled ? one([0, i && 2]) : some(3), front = some(2), now = shared ? first : samples(across, down);
        controls.push(["fcTL", Buffer.concat([u32(controls.length, across, down, x, y), u16(time, unit), bytes(after, front)])]);
        if (!shared) for (const [, piece] of split(compressed(now), "fdAT")) controls.push(["fdAT", Buffer.concat([u32(controls.length), piece])]);
        const light = looks(now, depth, kind, { ...known, ...look });
        steps.push({ place: [x, y, across, down], light, front: !!front, after: ["keep", "clear", i ? "restore" : "clear"][after], time: fraction(1000 * time, unit || 100) });
    }
    const still = split(compressed(first), "IDAT"), middle = cover ? [...still, ...controls] : [controls[0], ...still, ...controls.slice(1)];
    const chunks = [ihdr(w, h, depth, kind, interlaced), ["acTL", u32(count, plays)], ...extra, ...colors, ...middle, iend], readers = look?.exponent ? [] : ["chromium"];
    // ffmpeg expects no other chunks between those of a frame. It doesn't blend samples with 16 bits, or a frame that fills
    // everything and disappears. And it only reads the first frame if samples have less than 8 bits.
    const lost = kind & 4 && steps.some(({ front, after, place }, i) => i && front && (depth === 16 || after === "clear" && place[2] === w && place[3] === h));
    if (simple && !change && depth >= 8 && !lost) readers.push("ffmpeg");
    const file = pack(change ? change(chunks) : chunks), want = film(w, h, steps, { plays: plays || null, cover, ...facts });
    return { name: `${name}, type ${kind}, depth ${depth}`, file, want, soft, readers, others: {} };
}

// Chunks in unusual places, and chunks which all frames share
function* unusualAnimations() {
    const odd = gamma(100000), look = { exponent: decoding(100000) }, rgb = icc(), gray = icc({ space: "GRAY" }), text = ["tEXt", latin("Comment\0hello")];
    const behindControl = name => chunks => {
        const moved = chunks.filter(([other]) => other === name), rest = chunks.filter(([other]) => other !== name);
        return rest.toSpliced(rest.findIndex(([other]) => other === "fcTL") + 1, 0, ...moved);
    };
    const textsBehind = (...names) => chunks => chunks.flatMap(c => names.includes(c[0]) ? [c, text] : [c]);
    for (const name of ["acTL", "PLTE"]) yield animation(`${name} behind fcTL`, 3, 8, { simple: true, change: behindControl(name) });
    yield animation("texts between frames", 3, 8, { simple: true, change: textsBehind("acTL", "fcTL") });
    // Only the document allows this (4.9.2 and 14.3.2). No other decoder expects it.
    yield { ...animation("texts between the data of a frame", 3, 8, { simple: true, change: textsBehind("fdAT") }), readers: [] };
    // Black becomes transparent, and half of the pixels are black.
    for (const change of [undefined, behindControl("tRNS")]) yield animation("tRNS", 0, 1, { cover: false, extra: [["tRNS", bytes(0, 0)]], look: { key: [0] }, change });
    for (const change of [undefined, behindControl("gAMA")]) yield animation("gAMA", 2, 8, { cover: false, extra: [odd], look, change });
    for (const change of [undefined, behindControl("iCCP")]) yield animation("a profile", 2, 8, { cover: false, extra: [iccp(rgb)], profile: rgb, change });
    yield animation("a profile and gAMA", 2, 8, { extra: [iccp(rgb), odd], profile: rgb });
    yield animation("a gray profile and gAMA", 0, 8, { extra: [iccp(gray), odd], profile: gray });
    const large = icc({ space: "GRAY", size: 2 ** 19 + 4 });
    yield animation("a large gray profile and gAMA", 0, 8, { cover: true, extra: [iccp(large), odd], profile: large });
    for (let orientation = 1; orientation < 9; orientation++) yield animation(`orientation ${orientation}`, 6, 8, { extra: [["eXIf", exif(orientation)]], orientation });
}

async function testAnimations() {
    const cases = [...unusualAnimations()];
    for (const kind of types) for (const depth of depths[kind]) for (const soft of [false, true]) for (const simple of [false, true])
        for (let i = 0; i < 8; i++) cases.push(animation("a random animation", kind, depth, { soft, simple }));
    for (const cover of [false, true]) for (let i = 0; i < 6; i++) cases.push(animation("an animation with one frame", 6, 8, { count: 1, cover }));
    return compareValid(cases);
}

/* ---- Damaged files ---- */

// Files that break a single rule
function damaged() {
    const cases = [], samples = { w: 5, h: 4, n: 3, values: many(60, () => some(4)) }, rowsOf = samples => compress(scanlines(samples, 8, false));
    const pixels = rowsOf(samples), indices = rowsOf({ ...samples, n: 1, values: samples.values.slice(0, 20) });
    const start = ihdr(5, 4, 8, 2), picture = ["IDAT", pixels], text = ["tEXt", latin("Comment\0hello")], usual = [start, picture, iend];
    const palette = ["PLTE", Buffer.from(many(12, i => i))], alphas = ["tRNS", bytes(1, 2)], indexed = [ihdr(5, 4, 8, 3), palette, ["IDAT", indices], iend];
    // Behind each file are those who read it in spite of what is wrong.
    const add = (name, rule, chunks, ...readers) => cases.push({ name, rule, file: Buffer.isBuffer(chunks) ? chunks : pack(chunks), readers });
    const others = ["sharp", "ffmpeg", "chromium"];
    const header = (at, ...values) => [["IHDR", Buffer.concat([start[1].subarray(0, at), bytes(...values), start[1].subarray(at + values.length)])], picture, iend];

    const good = pack([start, text, picture, iend]);
    for (const [name, at, ...readers] of [["a text", 33 + 8, ...others], ["IDAT", good.indexOf("IDAT") + 5], ["IEND", good.length - 1, ...others], ["IHDR", 30, "ffmpeg"]])
        add(`a wrong CRC of ${name}`, "each chunk has the right CRC", good.map((v, i) => i === at ? v ^ 1 : v), ...readers);
    for (const n of [9, 20, 33, 60, good.length - 13]) add(`${n} bytes of ${good.length}`, missing, good.subarray(0, n));
    for (const n of [12, 5, 1]) add(`all but ${n} bytes`, missing, good.subarray(0, -n), "sharp", ...n === 1 ? ["chromium"] : []);
    add("a very long chunk", "numbers with four bytes are less than 2^31", Buffer.concat([good.subarray(0, 33), u32(2 ** 31), good.subarray(37)]));
    for (const [name, ...readers] of [["tE1t", "ffmpeg", "chromium"], ["tE t", "ffmpeg", "chromium"], ["\0\0\0\0", "ffmpeg"], ["IDA\xd4", "ffmpeg"]])
        add(`a chunk ${JSON.stringify(name)}`, "the type of a chunk has four letters", [start, [name, nothing], picture, iend], ...readers);
    add("no IHDR", "IHDR is the first chunk", usual.slice(1));
    add("a text in front of IHDR", "IHDR is the first chunk", [text, ...usual], "ffmpeg");
    add("no IDAT", missing, [start, iend]);

    const order = "the chunks are in the right order", second = "no other chunk is there twice";
    for (const c of [gamma(100000), iccp(icc()), ["sRGB", bytes(0)]]) {
        add(`${c[0]} behind PLTE`, order, indexed.toSpliced(2, 0, c), ...others);
        add(`${c[0]} behind the picture`, order, [start, picture, c, iend], ...others);
        add(`two ${c[0]} chunks`, second, [start, c, c, picture, iend], ...others);
    }
    add("tRNS in front of PLTE", order, indexed.toSpliced(1, 0, alphas), ...others);
    add("tRNS behind the picture", order, indexed.toSpliced(3, 0, alphas), "sharp", "chromium");
    add("PLTE behind the picture", order, [indexed[0], indexed[2], palette, iend], "ffmpeg");
    add("PLTE behind the picture, for type 2", order, [start, picture, palette, iend], ...others);
    add("two IHDR chunks", second, [start, ...usual]);
    add("two PLTE chunks", second, indexed.toSpliced(1, 0, palette), "ffmpeg");
    add("two tRNS chunks", second, indexed.toSpliced(2, 0, alphas, alphas), ...others);
    add("two eXIf chunks", second, [start, ["eXIf", exif(3)], picture, ["eXIf", exif(3)], iend], ...others);
    add("a text between IDAT chunks", "nothing is between the IDAT chunks", [start, ["IDAT", pixels.subarray(0, 9)], text, ["IDAT", pixels.subarray(9)], iend], "ffmpeg");
    for (const name of ["ABCD", "Text", "CgBI"]) add(`a chunk ${name}`, "all critical chunks are known", [start, [name, nothing], picture, iend], "ffmpeg");
    add("data in IEND", "IEND is empty", [start, picture, ["IEND", bytes(0)]], ...others);

    add("IHDR with 12 bytes", "IHDR has 13 bytes", [["IHDR", start[1].subarray(0, 12)], picture, iend]);
    add("IHDR with 14 bytes", "IHDR has 13 bytes", [["IHDR", Buffer.concat([start[1], bytes(0)])], picture, iend]);
    add("no width", "a picture has a width and a height", header(0, 0, 0, 0, 0));
    add("no height", "a picture has a width and a height", header(4, 0, 0, 0, 0));
    add("a very large height", "numbers with four bytes are less than 2^31", header(4, 0x80, 0, 0, 4));
    // Nobody has enough memory for these.
    const rows = "there is data for all rows", long = 2 ** 31 - 1;
    for (const [w, h] of [[long, 4], [5, long]]) for (const interlaced of [false, true]) add(`${w} x ${h}${interlaced ? ", interlaced" : ""}`, rows, [ihdr(w, h, 16, 6, interlaced), picture, iend]);
    for (const kind of [1, 5, 7, 8]) add(`type ${kind}`, "the type of color is 0, 2, 3, 4 or 6", header(9, kind));
    for (const kind of types) for (const depth of [0, 1, 2, 3, 4, 8, 16, 32]) if (!depths[kind].includes(depth))
        add(`depth ${depth} for type ${kind}`, "the depth fits to the type of color", header(8, depth, kind), ...[2, 6].includes(kind) && [2, 4].includes(depth) ? ["ffmpeg"] : []);
    add("compression method 1", "the compression method is 0", header(10, 1));
    add("filter method 1", "the filter method is 0", header(11, 1), "ffmpeg");
    add("filter method 64, as in MNG files", "the filter method is 0", header(11, 64), "ffmpeg");
    add("interlace method 2", "the interlace method is 0 or 1", header(12, 2));

    for (const [size, ...readers] of [[0], [1], [4, "chromium"], [769], [771]])
        add(`a palette with ${size} bytes`, "a palette has 1 to 256 colors with three bytes", indexed.with(1, ["PLTE", Buffer.alloc(size)]), "ffmpeg", ...readers);
    add("5 alpha values for 4 colors", "there are no more alpha values than colors", indexed.toSpliced(2, 0, ["tRNS", Buffer.alloc(5)]), ...others);
    // A profile for these samples has to be complete. This also counts for gray ones, which no result can keep.
    const colors = [start, picture], few = ihdr(5, 4, 8, 0), grays = [few, ["IDAT", indices]], cut = { change: stream => stream.subarray(0, stream.length >> 1) };
    for (const [space, [first, data]] of [["RGB ", colors], ["GRAY", grays]]) {
        const addProfile = (name, rule, chunk) => add(`${name} for ${space}`, rule, [first, gamma(100000), chunk, data, iend], ...others);
        addProfile("half of a profile", missing, iccp(icc({ space }), cut));
        for (const more of [1, -1]) addProfile(`a profile that says it has ${more} byte more`, "a color profile has the size that it says", iccp(icc({ space, more })));
    }
    // The first files that showed it, with gray samples and a gamma
    for (const [name, rule] of [["gray-breaks-off", missing], ["gray-longer", "a color profile has the size that it says"]])
        add(name, rule, readFileSync(new URL(`profiles/${name}.png`, import.meta.url)), ...others);
    add("no palette", "there is a palette", indexed.toSpliced(1, 1), "ffmpeg");
    const zeros = size => ["IDAT", compress(Buffer.alloc(size))], filter = at => ["IDAT", compress(Buffer.from(many(64, i => 5 * (i === at))))];
    for (const size of [0, 1, 16, 48, 63]) add(`${size} bytes for 4 rows of 16`, rows, [start, zeros(size), iend]);
    for (const at of [0, 48]) add(`filter 5 at ${at}`, "there are five types of filters", [start, filter(at), iend], "ffmpeg");

    // An animation with two frames. If one of them is damaged, a browser shows the still picture.
    const control = (number, { w = 5, h = 4, x = 0, y = 0, after = 0, front = 0 } = {}) => ["fcTL", Buffer.concat([u32(number, w, h, x, y), u16(1, 10), bytes(after, front)])];
    const frame = (number, data = pixels) => ["fdAT", Buffer.concat([u32(number), data])], frames = (n, plays = 0) => ["acTL", u32(n, plays)];
    const moving = [start, frames(2), control(0), picture, control(1), frame(2), iend];
    const change = (name, rule, changes, ...readers) => add(name, rule, moving.map((c, i) => changes[i] ?? c), ...readers);
    const count = "there are as many frames as acTL says", numbers = "the numbers of fcTL and fdAT chunks are 0, 1, 2 and so on", inside = "a frame is inside of the picture";
    change("acTL with 9 bytes", "acTL has 8 bytes", { 1: ["acTL", Buffer.alloc(9)] }, "ffmpeg", "chromium");
    for (const n of [0, 1, 3]) change(`${n} instead of 2 frames`, count, { 1: frames(n) }, "ffmpeg", "chromium");
    change("acTL with a very large number", "numbers with four bytes are less than 2^31", { 1: frames(2, 2 ** 31) }, "ffmpeg", "chromium");
    change("two acTL chunks", second, { 5: frames(2) }, "chromium");
    change("fcTL with 25 bytes", "fcTL has 26 bytes", { 4: ["fcTL", moving[4][1].subarray(0, 25)] }, "chromium");
    change("a frame without a width", "a frame has a width and a height", { 4: control(1, { w: 0 }) }, "chromium");
    change("a frame that is too wide", inside, { 4: control(1, { x: 1 }) }, "chromium");
    change("a frame that is too high", inside, { 4: control(1, { y: 1 }) }, "chromium");
    change("dispose 3", "there are three ways to dispose of a frame", { 4: control(1, { after: 3 }) }, "ffmpeg", "chromium");
    change("blend 2", "there are two ways to blend a frame", { 4: control(1, { front: 2 }) }, "chromium");
    change("a small first frame with the still picture", "the still picture is as large as all", { 2: control(0, { w: 4 }) });
    change("numbers from 1 on", numbers, { 2: control(1), 4: control(2), 5: frame(3) }, "ffmpeg");
    change("the same number twice", numbers, { 5: frame(1) }, "ffmpeg");
    change("fdAT without a number", missing, { 5: ["fdAT", bytes(0, 0)] }, "chromium");
    add("a frame without data", missing, [start, frames(2), picture, control(0), control(1), frame(2), iend], "chromium");
    add("IDAT in the second frame", "only the first frame can have IDAT chunks", [start, frames(2), control(0), frame(1), control(2), picture, iend], "ffmpeg");
    add("IDAT and fdAT in a frame", "the still picture has only IDAT chunks", [start, frames(1), control(0), picture, frame(1), iend], "ffmpeg", "chromium");
    add("fdAT in front of all frames", "only the still picture is in front of all frames", [start, frames(1), frame(0), control(1), picture, iend]);
    change("a damaged second frame", rows, { 5: frame(2, compress(Buffer.alloc(9))) });
    add("a damaged still picture that isn't a frame", rows, [start, frames(1), zeros(9), control(0), frame(1), iend], "ffmpeg", "chromium");
    return cases;
}

async function testDamaged() {
    const cases = damaged(), folder = new URL("../../proofs/Spec/", import.meta.url);
    const text = ["Deflate", "PngChunks", "PngColors", "PngPixels", "Apng"].map(name => readFileSync(new URL(`${name}.lean`, folder), "utf8")).join("");
    // Only results have to keep these two rules.
    const strict = ["no distance is larger than the window", "there are not more codes for distances than have a meaning"], broken = new Set([...cases, ...streams()].map(({ rule }) => rule));
    for (const [, rule] of text.matchAll(/(?:rule|damaged)\s+"([^"]+)"/g)) check(strict.includes(rule) || broken.has(rule), `no file breaks this rule: ${rule}`);
    await compareDamaged(cases);
    return `${cases.length} files break a single rule`;
}

/* ---- Random changes ---- */

// Do something wrong with the chunks of a file. Their checksums will be right.
function change(chunks) {
    // The first and the last chunk always have to be there.
    const [i, j] = many(2, () => often(10) ? some(chunks.length) : between(1, Math.max(1, chunks.length - 2))), [name, data] = chunks[i], at = some(data.length + 1);
    const others = [gamma(100000), gamma(45455), ["sRGB", bytes(0)], ["eXIf", exif(5)], ["tRNS", bytes(0, 1)], ["PLTE", Buffer.from(many(9, i => i))], ["abCD", nothing], ["abcD", nothing]];
    // Small numbers are likely to mean something.
    const other = () => chunks.with(i, [name, Buffer.concat([data.subarray(0, at), bytes(one([some(9), some(256)])), data.subarray(at + 1)])]);
    return one([
        () => chunks.with(i, chunks[j]).with(j, chunks[i]), () => chunks.toSpliced(j, 0, chunks[i]), () => chunks.toSpliced(i, 1), () => chunks.toSpliced(j, 0, one(others)),
        () => chunks.with(i, [name, data.subarray(0, at)]), () => chunks.with(i, [name, Buffer.concat([data, noise(between(1, 4))])]), other, other,
    ])();
}

// What the definition calls valid, our package has to convert.
async function testChanges(count) {
    const files = many(count, i => {
        const kind = one(types), depth = one(depths[kind]), size = [between(1, 8), between(1, 8)];
        const { file } = i % 2 ? animation("", kind, depth, { count: between(1, 3) })
            : picture(samplesFor(...size, depth, kind), depth, kind, { interlaced: often(50), hidden: kind < 4 && often(50) });
        let chunks = unpack(file);
        for (let times = between(1, 2); times--;) chunks = change(chunks);
        return pack(chunks);
    });
    const [movies, own] = await Promise.all([defined(files), byUs(files)]), accepted = new Map();
    movies.map(read).forEach((movie, i) => {
        if (!movie.steps) {
            const rule = reason(movie), n = accepted.get(rule) ?? [0, 0];
            accepted.set(rule, [n[0] + 1, n[1] + !own[i].webp.error]);
            return;
        }
        const screens = screensOf(movie);
        for (const format of ["webp", "png"]) {
            const fault = wrong(format, own[i][format], movie, screens);
            check(!fault, `after a change, our ${format} result has ${fault}`, files[i]);
        }
    });
    const broken = [...accepted.values()].reduce((sum, [n]) => sum + n, 0), list = [...accepted].filter(([, [, ours]]) => ours).sort((a, b) => b[1][1] - a[1][1]);
    return [`${count} files have random changes, and ${count - broken} of them are still valid. Our package reads some of the others:`,
        ...list.map(([rule, [n, ours]]) => `  ${ours} of ${n}: ${rule}`)].join("\n");
}

const start = performance.now();
for (const test of [() => testStreams(2000), testStills, testDecisions, testColors, testDeep, testAnimations, testDamaged, () => testChanges(1500)]) {
    console.log(await test());
    if (process.env.TIMES) console.log(`  ${((performance.now() - start) / 1000).toFixed(1)} s`);
}
finish();
