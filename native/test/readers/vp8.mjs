// Lossy WebP pictures: do native/proofs/Spec/Vp8.lean and other decoders see the same?
//
// Most files come from writers/vp8.mjs, others from the encoders of libwebp, libvpx and our package. For each of them, the
// planes have to be those of ffmpeg's own decoder, libwebp and libvpx, bit by bit, and our package has to show the colors
// that the definition means.
//
// The other files are at the limits of the format or damaged. The test prints which decoders show something else there, or
// refuse the file. Our package has to show the right colors of all valid ones.
import { readFileSync, readdirSync } from "node:fs";
import { isDeepStrictEqual } from "node:util";
import sharp from "sharp";
import { convert as convertGiven } from "../../../dist/lite-node.mjs";
import * as libwebp from "./libwebp.mjs";
import { check, defined, each, encoded, ffmpegStills, finish, ours, oursMoving, reason } from "./programs.mjs";
import { many, pngFile } from "./sources.mjs";
import { wide } from "../wide.mjs";
const convert = wide(convertGiven);
import { columns, filled, frame, join, meanSteps, modes, random, randomFrame, rareFrame, rows, segments, smallModes, stepsOf, strongFrame,
    tokenOf, tokens, waveSteps, webp, write, writePartitions, writePlain, zigzag } from "./writers/vp8.mjs";

const { some, one, between, often, noise } = random;

/* ---- Decoders ----
 *
 * Files are { name, data } with the bytes of a VP8 chunk. */

const half = n => n + 1 >> 1;

// What the definition says about each file: its picture, or the rule that it breaks
const definition = async files => (await defined(files.map(({ data }) => webp(data)))).map((movie, i) => {
    check(!movie.steps || movie.sound, `${files[i].name}: Movie.sound has to be true`, files[i].data);
    return movie.steps ? movie.steps[0].video : reason(movie);
});
const planesOf = ({ y, u, v }) => Buffer.from([...y, ...u, ...v]);

// The planes from all other decoders, or null for the files that they refuse
async function others(files) {
    const all = files.map(({ data }) => data), good = write(filled(frame(1, 1)));
    const [ffmpeg, libvpx] = await Promise.all(["vp8", "libvpx"].map(codec => ffmpegStills(all, good, codec, { layout: "yuv420p" })));
    return { ffmpeg, libvpx, libwebp: all.map(data => libwebp.planes(webp(data))) };
}

// The colors of all pixels, if those between two samples change smoothly (videoLight in Files.lean)
function colors({ w, h, y, u, v }) {
    // 3/4 of the nearest row or column of colors, and 1/4 of the next one on this side
    const near = (i, n) => [[i >> 1, 3 / 4], [Math.min(n - 1, Math.max(0, (i >> 1) + (i % 2 ? 1 : -1))), 1 / 4]];
    return many(w * h, i => {
        const across = near(i % w, half(w)), down = near(Math.floor(i / w), half(h));
        const [cb, cr] = [u, v].map(plane => (down.reduce((sum, [y, part]) => sum + across.reduce((sum, [x, more]) => sum + part * more * plane[half(w) * y + x], 0), 0) - 128) * 255 / 224);
        const light = (y[i] - 16) * 255 / 219, red = light + 1.402 * cr, blue = light + 1.772 * cb;
        return [red, (light - 0.299 * red - 0.114 * blue) / 0.587, blue].map(c => Math.min(255, Math.max(0, c)));
    });
}

/* ---- Comparisons ---- */

// Our package converts these files without losses. How far are its colors from those of the planes? Contract.lean allows
// 0.54, or a little more if a decoder rounds mixtures of samples first, which ours doesn't.
async function converted(files, videos) {
    const sources = files.map(({ data }) => webp(data)), found = await Promise.all([ours(sources), oursMoving(sources)]);
    let farthest = 0;
    files.forEach(({ name, data }, i) => {
        const want = colors(videos[i]);
        for (const { error, pixels = null, screens: [screen] = [] } of found.map(pictures => pictures[i])) {
            const shown = pixels ?? screen;
            check(!error && shown.length === 4 * want.length, `our package says ${error}: ${name}`, data);
            if (!error) want.forEach((color, at) => [...color, 255].forEach((value, j) => { farthest = Math.max(farthest, Math.abs(shown[4 * at + j] - value)); }));
        }
    });
    check(farthest < 0.54, `colors are ${farthest} away from the right ones`);
    return farthest.toFixed(3);
}

// All decoders show the same planes, bit by bit, and our package converts these files.
async function checkValid(kind, files) {
    const videos = await definition(files), planes = await others(files), good = videos.map(video => typeof video !== "string");
    files.forEach(({ name, data }, i) => {
        check(good[i], `${name}: the definition says that ${videos[i]}`, data);
        if (good[i]) for (const [decoder, found] of Object.entries(planes)) check(found[i]?.equals(planesOf(videos[i])), `${decoder} shows other planes for a file ${kind}: ${name}`, data);
    });
    const far = await converted(files.filter((_, i) => good[i]), videos.filter((_, i) => good[i]));
    console.log(`${files.length} files ${kind}: the planes of the definition are those of ffmpeg, libvpx and libwebp. Our colors are up to ${far} away.`);
    return videos;
}

/* ---- Files of encoders ---- */

// Something with smooth parts, edges and noise
function randomPicture(sizes = [1, 5, 16, 17, 31, 40, 48, 64]) {
    const w = one(sizes), h = one(sizes), waves = many(3, k => [between(20, 200), between(20, 200), k]), strength = one([20, 60, 120]), rough = one([0, 4, 30]);
    const step = many(3, () => between(-120, 120));
    const values = many(3 * w * h, i => {
        const at = Math.floor(i / 3), x = at % w, y = Math.floor(at / w), [across, down, start] = waves[i % 3];
        return 128 + strength * Math.sin(10 * x / across + 10 * y / down + start) + (y >= Math.floor(h / 3) && x >= w >> 1 ? step[i % 3] : 0) + between(-rough, rough);
    });
    return { w, h, rgb: Buffer.from(values.map(value => Math.min(255, Math.max(0, Math.round(value))))) };
}

// Patches of strong colors with sharp edges, and noise, so that it doesn't become a lossless file. From Q86 on, a picture whose steps are all two
// places coarser could also be one where all macroblocks have the coarser steps.
function colorfulPicture(side = 160) {
    const patches = many(1024, () => many(3, () => one([20, 235])));
    return { w: side, h: side, rgb: Buffer.from(many(3 * side ** 2, i => patches[32 * Math.floor(i / 3 / side / 5) + Math.floor(Math.floor(i / 3) % side / 5)][i % 3] + between(-12, 12))) };
}

// The VP8 chunk of a file that has nothing else
function chunkOf(name, file) {
    const size = file.readUInt32LE(16);
    check(file.toString("latin1", 12, 16) === "VP8 " && file.length === 20 + size + size % 2, `${name}: there is only a VP8 chunk`, file);
    return { name, data: file.subarray(20, 20 + size) };
}

// The first frame of a video from libvpx
async function byLibvpx(picture, options) {
    const video = await encoded(picture, "libvpx", "yuv420p", "ivf", options.split(" "));
    return { name: options, data: video.subarray(44, 44 + video.readUInt32LE(32)) };
}

async function testEncoders() {
    const pictures = many(24, () => randomPicture());
    await checkValid("of sharp", await Promise.all(pictures.map(async ({ w, h, rgb }, i) => {
        const options = { quality: [1, 5, 30, 60, 80, 95, 100][i % 7], effort: i % 5 };
        return chunkOf(JSON.stringify(options), await sharp(rgb, { raw: { width: w, height: h, channels: 3 } }).webp(options).toBuffer());
    })));
    await checkValid("of libwebp with many settings", pictures.map(picture => {
        const settings = { quality: some(101), method: some(7), segments: between(1, 4), sns: one([0, 50, 100]), strength: one([0, 20, 60, 100]), sharpness: some(8), strong: some(2),
            auto: some(2), partitions: some(4), memory: some(2), preprocessing: some(3), limit: one([0, 100]), passes: between(1, 4) };
        return chunkOf(JSON.stringify(settings), libwebp.encoded(picture, settings));
    }));
    await checkValid("of libvpx", await each(pictures, picture => byLibvpx(picture, `-crf ${between(4, 63)} -b:v 9M -sharpness ${some(8)} -slices ${one([1, 2, 4, 8])} -cpu-used ${between(-5, 5)} `
        + `-static-thresh ${one([0, 1000])} -tune ${one(["psnr", "ssim"])} -deadline ${one(["best", "good", "realtime"])}`)));
}

// The steps of a flat macroblock where those for colors are coarse (flatSteps in Lossy.lean)
const flatSteps = [meanSteps[7], waveSteps[22], 2 * meanSteps[14], Math.max(8, Math.floor(waveSteps[14] * 155 / 100)), meanSteps[7], waveSteps[22]];

// All steps and filters that our writer can have at this quality: the usual ones, finer and coarser ones, and those for flat areas (stepsOf, finerSteps, coarserSteps and flatSteps in Lossy.lean). more: how many places coarser all of them are
function ownSettings(quality, photo, more) {
    const [top, bottom] = quality < 75 ? [quality, 150] : [quality - 50, 50], place = many(128, n => n).findLast(n => top * 127 ** 3 <= bottom * (127 - n) ** 3);
    const usual = Math.min(127, place + Math.min(2, Math.max(0, place - 5) >> 2)), base = photo ? Math.min(127, usual + Math.min(2, Math.floor(usual / 10))) : usual, wave = Math.min(127, base + more);
    const finer = photo ? Math.max(8, Math.min(15, base - 3)) : 15, second = finer + 1 >> 1;
    const at = place => {
        const before = n => Math.max(0, place - n), waves = waveSteps[place], level = Math.floor((waves >> 2) * 200 / 256);
        return { steps: [meanSteps[before(finer)], waves, 2 * meanSteps[before(second)], Math.max(8, Math.floor(waveSteps[before(second)] * 155 / 100)), meanSteps[Math.min(117, before(finer))], waves], smoothing: level < 2 ? 0 : Math.min(63, level) };
    };
    const own = at(wave), places = many(128, n => n);
    return [own, at(places.find(n => 27 * waveSteps[wave] <= 32 * waveSteps[n])), at(places.findLast(n => 32 * waveSteps[n] <= 37 * waveSteps[wave])), ...own.steps[4] >= 12 ? [{ steps: flatSteps, smoothing: own.smoothing }] : []];
}

// A JPEG or a lossy WebP file with weak colors. Strong ones could make our package take the pixels instead of the planes.
const photoOf = (w, h, pixels, jpeg) => {
    const image = sharp(Buffer.from(pixels.map((v, i) => i % 4 < 3 ? 128 + (v - 128 >> 3) : 255)), { raw: { width: w, height: h, channels: 4 } }).removeAlpha();
    return (jpeg ? image.jpeg({ quality: 90 }) : image.webp({ quality: 90 })).toBuffer();
};

// The lossy results of our package are valid files with the right steps. Photos from JPEG and lossy WebP files have steps of their own, at each effort.
async function testOwn() {
    const qualities = [1, 10, 25, 40, 50, 60, 70, 75, 82, 90, 95, 99].flatMap(quality => [quality, quality, quality, quality]).concat(80, 84), colorful = qualities.length - 2;
    const files = [];
    let varied = 0, coarser = 0;
    for (const [i, quality] of qualities.entries())
        for (;;) {
            // Only pictures with 48 macroblocks have finer and coarser steps.
            const { w, h, rgb } = i >= colorful ? colorfulPicture() : i % 5 ? randomPicture() : randomPicture([160, 176]), pixels = Buffer.from(many(4 * w * h, i => i % 4 < 3 ? rgb[3 * (i >> 2) + i % 4] : 255));
            const source = i % 4 < 2 ? pngFile({ w, h, frames: [{ w, h, x: 0, y: 0, pixels }] }) : await photoOf(w, h, pixels, i % 4 === 2);
            const file = Buffer.from((await convert(source, { format: "webp", quality, effort: one(["fast", "balanced", "small"]) })).data);
            // A picture with few colors can become a lossless one at a high quality.
            if (file.toString("latin1", 12, 16) === "VP8L") continue;
            files.push(chunkOf(`quality ${quality}`, file));
            break;
        }
    (await checkValid("of our package", files)).forEach((video, i) => {
        check(video.simple === false && video.sharpness === 0, "our package uses the usual filter", files[i].data);
        // With many colored edges, all steps of a picture are up to two places coarser from Q80 to Q90, or one for a photo from Q85 on.
        const more = (qualities[i] > 90 || qualities[i] < (i % 4 > 1 ? 85 : 80) ? [0] : i % 4 > 1 ? [0, 1] : [0, 1, 2]).filter(more => {
            const known = ownSettings(qualities[i], i % 4 > 1, more);
            return video.macroblocks.every(({ steps, smoothing }) => known.some(k => k.smoothing === smoothing && isDeepStrictEqual(k.steps, steps)));
        });
        coarser += i >= colorful && more[0] > 0;
        check(more.length, `the steps or the smoothing are wrong at ${files[i].name}`, files[i].data);
        varied += new Set(video.macroblocks.map(m => m.steps[1])).size > 1;
    });
    check(varied > 4, "too few pictures have several kinds of steps");
    check(coarser === 2, "a picture with many colored edges lacks coarser steps");
}

/* ---- Frames of the writer ---- */

// The level of the filter for a macroblock (RFC 6386, 9.3 and 9.4)
function smoothingOf(f, { segment, mode }) {
    const clamp = level => Math.min(63, Math.max(0, level)), { segments: s, deltas } = f, change = s?.data ? s.level[segment] ?? 0 : 0;
    // All of these pictures stand for themselves, so only the first number for a source counts, and only the first one for a mode.
    const level = clamp(s?.data && s.absolute ? change : f.level + change) + (deltas?.[0] ?? 0) + (mode === "small" ? deltas?.[4] ?? 0 : 0);
    return f.level ? clamp(level) : 0;
}

// The steps and levels of all pieces of a macroblock: first those of Y, and then those of both colors
function termsOf(f, m) {
    const [first, second, color] = stepsOf(f, m.segment);
    const square = (levels, start, steps) => {
        const all = Array(16).fill(0);
        levels.forEach((level, i) => { all[zigzag[start + i]] = level; });
        return all.map((level, k) => [steps[Math.min(k, 1)], level]);
    };
    const bright = m.levels.slice(1, 17), pieces = m.mode === "small" ? bright.map(levels => square(levels, 0, first))
        : [[...square(m.levels[0], 0, second), ...bright.flatMap(levels => square(levels, 1, first).slice(1))]];
    return [...pieces, ...m.levels.slice(17).map(levels => square(levels, 0, color))];
}

// The exact samples of all pieces, put together to planes of whole macroblocks
function unfiltered(f, { macroblocks }) {
    const sides = [16, 8, 8], planes = sides.map(side => Array(side * side * rows(f) * columns(f)));
    let count = 0;
    for (const { plane, x, y, side, samples } of macroblocks.flatMap(({ pieces }) => pieces))
        samples.forEach((sample, i) => {
            const at = sides[plane] * columns(f) * (y + Math.floor(i / side)) + x + i % side;
            count += planes[plane][at] === undefined;
            planes[plane][at] = sample;
        });
    check(count === 16 * 24 * rows(f) * columns(f), "each place of a frame has one piece");
    return planes.flat();
}

async function testRandom() {
    const frames = many(150, () => randomFrame()), macroblocks = frames.flatMap(f => f.macroblocks), sizes = macroblocks.flatMap(m => m.levels.flat()).map(Math.abs);
    const all = (found, wanted, what) => check(isDeepStrictEqual(new Set(found), new Set(wanted)), `the random frames have all ${what}`);
    all(macroblocks.map(m => m.mode), ["small", ...modes], "modes");
    all(macroblocks.map(m => m.color), modes, "modes for colors");
    all(macroblocks.flatMap(m => m.small ?? []), smallModes, "small modes");
    all(sizes.map(tokenOf), tokens, "tokens");
    all(frames.filter(f => rows(f) > 8).map(f => f.partitions), [0, 1, 2, 3], "numbers of partitions");
    const files = frames.map((f, i) => ({ name: `frame ${i}`, data: write(f) })), videos = await checkValid("of the writer", files);
    let farthest = 0;
    videos.forEach((video, i) => {
        const f = frames[i], { data } = files[i];
        check(video.simple === !!f.simple && video.sharpness === f.sharpness, "a frame has the filter that was written", data);
        check(isDeepStrictEqual(video.macroblocks.map(({ steps, smoothing, pieces }) => ({ steps, smoothing, terms: pieces.map(({ terms }) => terms) })),
            f.macroblocks.map(m => ({ steps: stepsOf(f, m.segment).flat(), smoothing: smoothingOf(f, m), terms: termsOf(f, m) }))),
        "each macroblock has the steps, levels and smoothing that were written", data);
        // Level 0 turns the filter off for the same macroblocks.
        const bare = libwebp.planes(webp(write({ ...f, w: 16 * columns(f), h: 16 * rows(f), level: 0 })));
        unfiltered(f, video).forEach((sample, at) => { farthest = Math.max(farthest, Math.abs(Math.min(255, Math.max(0, sample)) - bare[at])); });
    });
    check(farthest <= 2, `an exact sample is ${farthest} away from that of a decoder`);
    console.log(`The steps, levels and smoothing of each macroblock are what was written. A prediction and its patterns, without rounding, are up to ${farthest.toFixed(3)} away from a decoder's sample before the filter.`);
}

/* ---- Files that decoders understand in different ways ---- */

// A frame of macroblocks which only have levels in these squares: Y2, the first one of Y, or that of U
const alike = (mode, { y2 = [], y = [], u = [] }) => frame(48, 48, { level: 40, quantizer: [127, null, null, null, null, null],
    macroblocks: Array(9).fill({ segment: 0, mode, small: Array(16).fill("dc"), color: "dc", skip: false, levels: many(25, i => ({ 0: y2, 1: y, 17: u })[i] ?? []) }) });

// Valid frames that no encoder writes, and the decoders which don't show what RFC 6386 says
function unusual() {
    const small = more => filled(frame(48, 48, { quantizer: [30, null, null, null, null, null], ...more }));
    return [
        ["segments without numbers for them", ["libwebp"], small({ level: 40, segments: segments({ chances: [128, 128, 128], data: false }) })],
        ["the level 60 + 40 is clamped before 50 is taken away", ["ffmpeg", "libwebp"], small({ level: 60, segments: segments({ level: [40, 0, 0, 0] }), deltas: [-50, ...Array(7).fill(null)] })],
        ["the index 120 + 40 isn't clamped before 15 is taken away", ["libvpx"], small({ quantizer: [120, ...Array(5).fill(-15)], segments: segments({ quantizer: [40, 0, 0, 0] }) })],
        ["a sum with more than 16 bits before the last shift", ["ffmpeg", "libvpx", "libwebp"], alike("dc", { u: [248, 100] })],
    ];
}

async function testUnusual() {
    const cases = unusual(), files = cases.map(([name, , f]) => ({ name, data: write(f) })), videos = await definition(files), planes = await others(files);
    console.log("Valid frames that encoders don't write:");
    files.forEach(({ name, data }, i) => {
        const different = Object.keys(planes).filter(decoder => typeof videos[i] === "string" || !planes[decoder][i]?.equals(planesOf(videos[i])));
        check(isDeepStrictEqual(different, cases[i][1]), `${name}: other planes from ${different.join(", ")}`, data);
        console.log(`  ${name}: other planes from ${different.join(", ")}`);
    });
    console.log(`  Our colors are up to ${await converted(files, videos)} away.`);
    const more = [...many(100, rareFrame), ...many(400, strongFrame)].map((f, i) => ({ name: `rare frame ${i}`, data: write(f) })), found = await definition(more);
    const valid = more.map((file, i) => [file, found[i]]).filter(([file, video]) => {
        check(typeof video !== "string" || video === "the numbers in the transforms fit into 16 bits", `${file.name}: the definition says that ${video}`, file.data);
        return typeof video !== "string";
    });
    // The exact samples are an eighth of the last sums.
    const wide = valid.filter(([, { macroblocks }]) => macroblocks.some(({ pieces }) => pieces.some(({ samples }) => samples.some(sample => Math.abs(sample) > 2 ** 12 + 256)))).length;
    check(wide > 50, `only ${wide} random frames have sums with more than 16 bits`);
    console.log(`  ${valid.length} random frames like these, ${wide} of them with such sums: up to ${await converted(valid.map(([file]) => file), valid.map(([, video]) => video))} away.`);
}

// Files that break a rule of the definition
function damaged() {
    const f = filled(frame(48, 48, { partitions: 1, level: 20 })), [first, others] = writePartitions(f), good = join(f, first, others), second = 10 + first.length;
    const end = "nothing is missing at the end", start = "a partition starts with a byte below 255", zeros = "a level of 0 has another level behind it", size = "the numbers in the transforms fit into 16 bits";
    const bytes = (...parts) => Buffer.concat(parts.map(part => Buffer.from(part)));
    const skipped = { ...frame(48, 48, { level: 20, skip: 1 }), macroblocks: f.macroblocks.map(m => ({ ...m, skip: true, levels: Array(25).fill([]) })) };
    return [
        ["the frame is a key frame", "another kind of frame", join(f, first, others, { inter: 1 })],
        ["the version is from 0 to 3", "version 4", join({ ...f, version: 4 }, first, others)],
        ["the frame is there to be shown", "a hidden frame", join(f, first, others, { shown: 0 })],
        ["a key frame has its start code", "another start code", join(f, first, others, { start: [0x9d, 1, 0x2b] })],
        ["a frame has pixels", "no columns", join({ ...f, w: 0 }, first, others)],
        ["a frame has pixels", "no rows", join({ ...f, h: 0 }, first, others)],
        [end, "9 bytes", good.subarray(0, 9)],
        [end, "a first partition that goes on behind the file", bytes(writePlain(f, good.length), good.subarray(10))],
        [end, "a partition that goes on behind the file", bytes(good.subarray(0, second), [255, 255, 0], good.subarray(second + 3))],
        [end, "a first partition without its last 3 bytes", join(f, first.subarray(0, -3), others)],
        [end, "a partition without its last 2 bytes", join(f, first, [others[0].subarray(0, -2), others[1]])],
        [end, "a last partition without its last 2 bytes", good.subarray(0, -2)],
        [end, "an empty partition that nobody needs", join(skipped, writePartitions(skipped)[0], [Buffer.alloc(0)])],
        [start, "255 at the start of the first partition", join(f, bytes([255], first.subarray(1)), others)],
        [start, "255 at the start of the last partition", join(f, first, [others[0], bytes([255], others[1].subarray(1))])],
        [zeros, "only levels of 0 in Y2", write(alike("dc", { y2: Array(16).fill(0) }))],
        [zeros, "levels of 0 up to the end in Y", write(alike("small", { y: [3, ...Array(15).fill(0)] }))],
        [zeros, "levels of 0 up to the end in U", write(alike("dc", { u: [3, ...Array(15).fill(0)] }))],
        [size, "a level of Y2 that is 105 * 314", write(alike("dc", { y2: [105] }))],
        [size, "a level of Y that is -209 * 157", write(alike("small", { y: [-209] }))],
        [size, "(104 + 60) * 314 behind the first pass for Y2", write(alike("dc", { y2: [104, 0, 0, 60] }))],
    ].map(([rule, name, data]) => ({ rule, name, data }));
}

// A file with random changes behind the plain bytes. Many go on behind their end, so that they don't lack bytes.
function changed(i) {
    const data = Buffer.concat([write(randomFrame([1, 15, 17, 33])), noise(often(60) ? 200 : 0)]);
    for (let times = between(1, 3); times--;) data[between(10, data.length - 1)] = some(256);
    return { name: `change ${i}`, data };
}

// No sum in the inverse transforms of this piece is larger. Each of the two passes multiplies by 1.307 at most, and 20 is more
// than all of its rounding.
function largestSum({ side, terms }) {
    const sum = list => list.reduce((a, b) => a + b, 0), sizes = terms.map(([step, level]) => Math.abs(step * level)), second = sizes.slice(0, 16);
    return 1.71 * Math.max(sum(second), ...side === 16 ? many(16, i => sum(second) / 8 + 1 + sum(sizes.slice(16 + 15 * i, 31 + 15 * i))) : []) + 20;
}

// What do decoders do with damaged files? Our package refuses them with a code, or converts them, but never crashes.
async function checkRefused(files, rules) {
    const planes = await others(files), names = Object.keys(planes), results = await ours(files.map(({ data }) => webp(data)));
    for (const rule of [...new Set(rules)].sort()) {
        const places = rules.flatMap((other, i) => other === rule ? [i] : []);
        const refused = names.map(name => `${name} ${places.filter(i => !planes[name][i]).length}`), agreed = places.filter(i => names.every(name => planes[name][i] && planes[name][i].equals(planes[names[0]][i])));
        console.log(`  ${String(places.length).padStart(4)} files, refused by ${refused.join(", ")}, the same everywhere ${agreed.length}: ${rule}`);
    }
    files.forEach(({ name, data }, i) => check(results[i].pixels || /^[A-Z_]+$/.test(results[i].error), `our package says ${results[i].error}: ${name}`, data));
}

async function testDamaged() {
    const files = damaged(), rules = files.map(({ rule }) => rule);
    (await definition(files)).forEach((found, i) => check(found === rules[i], `${files[i].name}: the definition says ${typeof found === "string" ? `that ${found}` : "nothing"}`, files[i].data));
    // Vp8l.lean is about lossless pictures.
    const folder = new URL("../../proofs/Spec/", import.meta.url), text = readdirSync(folder).filter(name => /^Vp8[.A-Z]/.test(name)).map(name => readFileSync(new URL(name, folder), "utf8")).join("");
    check(isDeepStrictEqual(new Set(rules), new Set(Array.from(text.matchAll(/rule "(.*?)"/g), ([, rule]) => rule))), "there is a file for each rule");
    console.log(`${files.length} files break a single rule:`);
    await checkRefused(files, rules);
}

async function testChanges() {
    const files = many(200, changed), videos = await definition(files), split = good => files.map((file, i) => [file, videos[i]]).filter(([, video]) => (typeof video !== "string") === good);
    const valid = split(true), planes = await others(valid.map(([file]) => file)), agreed = new Map();
    valid.forEach(([{ name, data }, video], i) => {
        const same = Object.keys(planes).filter(decoder => planes[decoder][i]?.equals(planesOf(video))), wide = video.macroblocks.some(({ pieces }) => pieces.some(piece => largestSum(piece) >= 2 ** 15));
        check(planes.libwebp[i], `libwebp refuses ${name}`, data);
        check(same.length || wide, `no decoder shows the planes of ${name}`, data);
        const kind = wide ? "could have sums with more than 16 bits" : `show the same in ${same.join(", ")}`;
        agreed.set(kind, (agreed.get(kind) ?? 0) + 1);
    });
    console.log(`${files.length} files have random changes, and ${valid.length} of them are still valid. Our colors are up to ${await converted(valid.map(([file]) => file), valid.map(([, video]) => video))} away.`);
    for (const [kind, count] of agreed) console.log(`  ${String(count).padStart(4)} ${kind}`);
    const bad = split(false);
    await checkRefused(bad.map(([file]) => file), bad.map(([, rule]) => rule));
}

// Even zero leaves room for both bits (RFC 6386, 7.2). Changing chances
// changes the bytes of the partitions, but none of the samples.
async function testChances() {
    const updates = new Map(many(4 * 8 * 3 * 11, i => [i, i % 2 ? 255 : 0]));
    const files = [[1, 1, 0], [65, 145, 3]].flatMap(([w, h, partitions]) => {
        const f = filled(frame(w, h, { partitions, skip: 0, segments: segments({ chances: [0, 0, 255] }) }), 80);
        return [f, { ...f, updates }].map(picture => ({ name: `${w} × ${h}, ${picture.updates.size} changes`, data: write(picture) }));
    });
    const videos = await checkValid("with chances at both ends of the range", files);
    for (let i = 0; i < files.length; i += 2) check(planesOf(videos[i]).equals(planesOf(videos[i + 1])), "the chances changed samples", files[i + 1].data);
}

const start = performance.now();
for (const test of [testEncoders, testOwn, testRandom, testUnusual, testDamaged, testChanges, testChances]) {
    await test();
    if (process.env.TIMES) console.log(`  ${((performance.now() - start) / 1000).toFixed(1)} s`);
}
finish();
