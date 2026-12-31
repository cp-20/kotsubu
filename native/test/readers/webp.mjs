// WebP files: do native/proofs/Spec/Webp.lean, Alpha.lean and Vp8l.lean say the same as other decoders and our package?
//
// libwebp has two readers for the container. Its decoder has one, which we call directly. Its demuxer has the other one,
// which sharp uses. ffmpeg has its own decoders for lossless pictures and for alpha, but it reads no animations.
//
// Most files come from writers/webp.mjs, others from the encoders of libwebp and of our package. The colors of lossy
// pictures have a test of their own (vp8.mjs). Here we check their alpha and how their colors mix in animations.
import { isDeepStrictEqual } from "node:util";
import sharp from "sharp";
import { convert } from "../../../dist/lite-node.mjs";
import { bySharp, check, defined, each, ffmpegStills, finish, fromPlanes, levels, light, lights, near, ours, oursAsPng, oursMoving, profileOf, reason, sure, turned, usable } from "./programs.mjs";
import { decoded } from "./libwebp.mjs";
import { forEachFrame, many, movie as randomMovie, pixels, pngFile, readPng } from "./sources.mjs";
import { alphaWithGroups, anim, anmf, Bits, bundled, chunk, chunks, Code, distance, emptyCache, exif, flags, icc, normal, only, plain, random,
    randomPicture, riff, smallest, split, use, used, vp8x, withBits, withCodes, withGroups, writeStream } from "./writers/webp.mjs";

const { some, one, between, often } = random;
const { animation, alpha } = flags;

/* ---- The other decoders ---- */

const byLibwebp = file => {
    const picture = decoded(file);
    return picture && { w: picture.w, h: picture.h, screens: [picture.pixels] };
};

// The pixels from ffmpeg, or null. The colors of a lossless picture are exact, but the alpha of a lossy one only stays the
// same in its own plane.
async function byFfmpeg(files) {
    const good = riff(lossless(solid(1, 1, 0, 0, 0, 0)));
    const [colors, planes] = await Promise.all([{}, { filter: "format=yuva420p,extractplanes=a", layout: "gray" }].map(options => ffmpegStills(files, good, "webp", options)));
    return colors.map((pixels, i) => pixels && files[i].includes("VP8 ") ? pixels.map((v, j) => j % 4 === 3 ? planes[i][j >> 2] : v) : pixels);
}

/* ---- Comparisons ---- */

const lossyIn = movie => movie.steps.some(step => step.video);

function videoLight({ w, h, y, u, v, alpha }, black) {
    if (black) return many(w * h, i => [0, 0, 0, alpha?.[i] ?? 255]);
    const colors = fromPlanes([...y, ...u, ...v], w, h, { across: 2, down: 2, matrix: 6, smooth: true }, levels(8, false));
    return alpha ? colors.map((pixel, i) => pixel.map(c => c * alpha[i] / 255)) : colors;
}

// What a movie shows after each step
function screensOf(movie, colors = false) {
    const { w, h } = movie, black = !colors && lossyIn(movie), screens = [];
    let screen = many(w * h, () => [0, 0, 0, 0]);
    for (const { place: [left, top, across, down], front, after, pixels, video } of movie.steps) {
        const picture = video ? videoLight(video, black) : light({ pixels });
        screen = [...screen];
        for (let i = 0; i < across * down; i++) {
            const at = w * (top + Math.floor(i / across)) + left + i % across, pixel = black ? [0, 0, 0, picture[i][3]] : picture[i];
            screen[at] = front ? pixel.map((v, j) => v + screen[at][j] * (255 - pixel[3]) / 255) : pixel;
        }
        screens.push(screen);
        if (after === "clear") screen = screen.map((pixel, i) => i % w >= left && i % w < left + across && i >= w * top && i < w * (top + down) ? [0, 0, 0, 0] : pixel);
    }
    return screens;
}

// Does a program show this movie, whose screens are these?
function judge(name, found, movie, screens) {
    if (!found?.w) return "refused";
    const { steps, w, h } = movie, ours = name === "ours", swap = ours && movie.orientation > 4, black = lossyIn(movie);
    if (found.w !== (swap ? h : w) || found.h !== (swap ? w : h) || found.screens.length !== steps.length) return "other";
    if (steps.length > 1 && !isDeepStrictEqual([found.times, found.plays], [steps.map(step => step.time), movie.plays ?? 0])) return "other";
    if (ours && !isDeepStrictEqual(found.profile, usable(movie.profile))) return "other";
    let tolerance = 1e-6;
    return screens.every((screen, i) => {
        // Our package rounds alpha and the colors of a mixture to the nearest levels. libwebp always rounds down.
        if (i && steps[i].front) tolerance += ours ? 1 : 2;
        return near(ours ? turned(screen, w, h, movie.orientation) : screen, lights(found.screens[i], black), tolerance);
    }) ? "same" : "other";
}

// Does VP8X say that this is an animation? Metadata and unknown chunks can be in front of it.
const moving = file => !!((chunks(file.subarray(12)).find(([name, data]) => name === "VP8X" && data.length)?.[1][0] ?? 0) & animation);

// For each file: what the definition says, all screens, and a verdict about each program: "same", "other" or "refused".
// It's "read" if the definition doesn't read the file.
async function verdicts(files) {
    const [movies, demuxed, own, others] = await Promise.all([defined(files), bySharp(files), oursMoving(files), byFfmpeg(files)]);
    return each(files, async (file, i) => {
        const movie = movies[i], { w, h } = movie, pixels = others[i];
        // ffmpeg doesn't say which size a picture has.
        const found = { libwebp: byLibwebp(file), sharp: demuxed[i], ffmpeg: pixels && { w: pixels.length === 4 * w * h ? w : -1, h, screens: [pixels] }, ours: own[i].error ? null : movie.steps ? forEachFrame(own[i], movie.steps.map(({ time }) => time)) : own[i] };
        if (!movie.steps) return { movie, verdict: Object.fromEntries(Object.entries(found).map(([name, some]) => [name, some ? "read" : "refused"])) };
        check(movie.sound, "Movie.sound has to be true", file);
        // These two only read still pictures.
        if (moving(file)) ["libwebp", "ffmpeg"].forEach(name => delete found[name]);
        if (found.ours) found.ours.profile = await profileOf(own[i].file);
        const screens = screensOf(movie);
        return { movie, screens, verdict: Object.fromEntries(Object.entries(found).map(([name, some]) => [name, judge(name, some, movie, screens)])) };
    });
}

/* ---- Valid files, with what is in them ----
 *
 * Everybody has to show the same, except for those who are named: their verdict is "refused", or "other". */

const solid = (w, h, ...color) => ({ w, h, pixels: Buffer.concat(many(w * h, () => Buffer.of(...color))) });
const noise = (w, h) => ({ w, h, pixels: random.noise(4 * w * h) });
const lossless = (picture, hint = 1, more = "") => chunk("VP8L", Buffer.concat([plain(picture, hint), Buffer.from(more)]));

// The VP8 chunk of a picture without alpha
async function lossy(w, h, samples = random.noise(3 * w * h)) {
    const file = await sharp(samples, { raw: { width: w, height: h, channels: 3 } }).webp({ quality: 50 }).toBuffer();
    return chunk("VP8 ", chunks(file.subarray(12)).find(([name]) => name === "VP8 ")[1]);
}

// The palette goes from 15 to 255 in steps of 15. Seventeen levels need one
// byte per index. With a color cache the reader has to keep the indices until
// after decoding, even when only green is used.
function cachedAlpha(w, h) {
    const bits = new Bits(), other = many(4, () => only(0)).flat();
    const palette = [[7, 3], [16, 8], [0, 1], ...only(15), ...other];
    const main = [[0, 1], [1, 1], [1, 4], [0, 1], ...only(0, 16), ...other];
    for (const [value, length] of [...palette, ...main]) bits.put(value, length);
    for (let i = 0; i < w * h; i++) bits.put(i & 1, 1);
    return chunk("ALPH", Buffer.concat([Buffer.of(1), bits.bytes()]));
}

// Pixels as the program prints them: the colors are multiplied with alpha.
const divisor = (a, b) => b ? divisor(b, a % b) : a;
const shown = ({ w, h, pixels }) => ({ w, h, pixels: [...pixels].map((value, i) => {
    if (i % 4 === 3) return value;
    const product = value * pixels[i | 3], common = divisor(product, 255);
    return common === 255 ? product / 255 : `${product / common}/${255 / common}`;
}) });

// What the program has to print. A step has its place, picture, front, after and time.
const film = (w, h, steps, { animated = true, plays = 1, orientation = 1, profile = null } = {}) => ({
    kind: "webp", w, h, sound: true, cover: false, animated, plays, orientation, profile: profile && [...profile],
    steps: steps.map(([place, picture, front, after, time]) => ({ place, front, after, time, pixels: shown(picture) })),
});
const still = (picture, more) => film(picture.w, picture.h, [[[0, 0, picture.w, picture.h], picture, false, "keep", 0]], { animated: false, ...more });
const row = (...pixels) => ({ w: pixels.length, h: 1, pixels: Buffer.from(pixels.flat()) });

// A picture with a copy of a single pixel for each of the 120 distance codes
function nearby() {
    const [w, h] = [17, 16], green = new Code([...many(255, i => [i, 8]), [255, 9], [256, 9]]);
    const color = new Code(many(256, i => [i, 8])), far = new Code(many(14, i => [i, i < 12 ? 4 : 3])), bits = withCodes(w, h, green, color, color, color, far);
    const picture = noise(w, h), at = i => picture.pixels.subarray(4 * i, 4 * i + 4);
    for (let i = 0; i < w * h; i++) {
        if (i >= 140 && i < 260) {
            const [prefix, more, count] = split(i - 139);
            green.put(bits, 256);
            far.put(bits, prefix);
            bits.put(more, count);
            at(i).set(at(i - distance(i - 139, w)));
        } else [1, 0, 2, 3].forEach((j, k) => (k ? color : green).put(bits, at(i)[j]));
    }
    return [riff(chunk("VP8L", bits.bytes())), still(picture)];
}

// A picture with the smallest and the largest length of each prefix code. Each copy repeats the pixel before it.
function lengths() {
    const ends = many(24, prefix => [smallest(prefix)[0], smallest(prefix + 1)[0] - 1]).flat(), all = ends.reduce((sum, n) => sum + n + 1, 0);
    const w = 128, h = Math.ceil(all / w), pixels = [];
    const green = new Code([...many(8, i => [i, 5]), ...many(24, i => [256 + i, 5])]), zero = new Code([[0, 1]]);
    const bits = withCodes(w, h, green, zero, zero, new Code([[255, 1]]), new Code([[1, 1]]));          // distance code 2 is the pixel on the left
    [...ends, ...Array(w * h - all).fill(0)].forEach((n, i) => {
        green.put(bits, i % 8);
        if (n) {
            const [prefix, more, count] = split(n);
            green.put(bits, 256 + prefix);
            bits.put(more, count);
        }
        for (let j = 0; j <= n; j++) pixels.push(0, i % 8, 0, 255);
    });
    return [riff(chunk("VP8L", bits.bytes())), still({ w, h, pixels: Buffer.from(pixels) })];
}

// Fill the first 2^20 pixels with runs of 4096. Copies at the greatest
// distance then cross rows and wrap around the reader's buffer twice.
async function testFar() {
    const w = 521, h = 4096, limit = 1 << 20, back = distance(limit, w);
    const values = [0, 97, 255], green = new Code([...values, 279].map(v => [v, 2])), zero = new Code([[0, 1]]), far = new Code([[1, 1], [39, 1]]);
    const bits = withCodes(w, h, green, zero, zero, new Code([[255, 1]]), far), pixels = Buffer.alloc(4 * w * h);
    for (let at = 0; at < w * h; at += 4096) {
        if (at < limit) {
            const value = values[at / 4096 % values.length];
            green.put(bits, value);
            pixels.fill(Buffer.of(0, value, 0, 255), 4 * at, 4 * (at + 4096));
        } else {
            pixels.copy(pixels, 4 * at, 4 * (at - back), 4 * (at - back + 4096));
        }
        const [length, more, count] = split(at < limit ? 4095 : 4096), [code, extra, n] = split(at < limit ? 2 : limit);
        green.put(bits, 256 + length);
        bits.put(more, count);
        far.put(bits, code);
        bits.put(extra, n);
    }
    const file = riff(chunk("VP8L", bits.bytes())), [picture] = await ours([file]);
    check(decoded(file)?.pixels.equals(pixels), "libwebp shows other colors for the longest distance", file);
    check(picture.pixels?.equals(pixels), "our package shows other colors for the longest distance", file);
    console.log("The longest distance also works after two turns of the buffer.");
}

const nobody = { libwebp: "refused", sharp: "refused", ffmpeg: "refused" };
const unknown = chunk("abcd", Buffer.from("odd")), noPadding = unknown.subarray(0, -1);
const black = [...only(0), ...only(0), ...only(255), ...only(0)];          // codes for red, blue, alpha and distances

function simpleCases(add) {
    const p = noise(5, 3), picture = lossless(p), whole = still(p), opaque = { ...p, pixels: p.pixels.map((v, i) => i % 4 === 3 ? 255 : v) };
    add("simple", riff(picture), whole);
    add("simple, opaque", riff(lossless(opaque, 0)), still(opaque));
    add("more data behind the end", Buffer.concat([riff(picture), Buffer.from("RIFFmore")]), whole);
    add("unknown chunk behind a simple file", riff(picture, unknown), whole);
    add("padding that isn't zero", riff(picture, noPadding, Buffer.from("x")), whole);
    add("EXIF behind a simple file", riff(picture, exif(6)), still(p, { orientation: 6 }));
    add("more bytes behind the last pixel", riff(lossless(p, 1, "12345")), whole);
    add("no alpha hint, but alpha", riff(lossless(p, 0)), whole, { sharp: "other" });

    // Codes and copies which programs rarely write. The first 3 bits say that there's no transform, no cache and one group.
    const green = (...values) => still(row(...values.map(value => [0, value, 0, 255])));
    add("two symbols", withBits(2, 1, [0, 3], ...only(7, 9), ...black, [0b01, 2]), green(9, 7));
    add("the larger symbol first", withBits(2, 1, [0, 3], ...only(9, 7), ...black, [0b01, 2]), green(9, 7), { ffmpeg: "other" });
    // This red takes no bits. ffmpeg reads one for each pixel.
    add("the same symbol twice", withBits(3, 1, [0, 3], ...only(7, 9), ...only(3, 3), ...black.slice(4), [0b011, 3]),
        still(row([3, 9, 0, 255], [3, 9, 0, 255], [3, 7, 0, 255])), { ffmpeg: "other" });
    add("a single symbol whose code has 7 bits", withBits(2, 1, [0, 3], ...normal([0, 7, ...Array(278).fill(0)]), ...black), green(1, 1));
    // Three colors, each the one before plus (0, 8, 0, 255). Their numbers take 2 bits, so a pixel can have the number 3.
    const table = [[0b111, 3], [2, 8], [0, 1], ...only(8), ...black];
    add("a number behind the color table", withBits(4, 1, ...table, [0, 3], ...only(0b11100100), ...black),
        still(row([0, 8, 0, 255], [0, 16, 0, 254], [0, 24, 0, 253], [0, 0, 0, 0])));
    // All literals are opaque, but the first pixel comes from a place of the cache that nobody has written, or from behind the end of a table
    // with one opaque color. The rest is (0, 5, 0, 255), or that color. There is no hint, and a loop reads so many pixels.
    const withoutHint = file => Buffer.from(file.map((byte, i) => i === 24 ? byte & ~16 : byte)), count = 20 * 20 - 1;
    const first = (color, rest) => still({ w: 20, h: 20, pixels: Uint8Array.from([color, ...many(count, () => rest)].flat()) });
    for (const place of [0, 1]) {
        const codes = [...normal(many(282, i => i === 5 ? 1 : i >= 280 ? 2 : 0)), ...black], pixels = [[place ? 0b11 : 0b01, 2], ...many(count, () => [0, 1])];
        add(`an empty place of the cache, ${place}`, withoutHint(withBits(20, 20, [0, 1], [1, 1], [1, 4], [0, 1], ...codes, ...pixels)), first([0, 0, 0, 0], [0, 5, 0, 255]), { sharp: "other" });
        add(`an empty place of the cache, ${place}, with predictions`, withoutHint(withBits(20, 20, [0b001, 3], [7, 3], [0, 1], ...only(1), ...black, [0, 1], [1, 1], [1, 4], [0, 1],
            ...codes.slice(0, -16), ...only(0), ...only(0), ...only(0), ...only(0), ...pixels)), still({ w: 20, h: 20, pixels: Uint8Array.from(many(400, i => [0, 5 * (i % 20 + Math.floor(i / 20)), 0, 255]).flat()) }));
    }
    const one = [[0b111, 3], [0, 8], [0, 1], ...only(8), ...black], two = [...only(0, 1), ...black];
    add("only the color of a table with one", withoutHint(withBits(20, 20, ...one, [0, 3], ...only(0), ...black)), first([0, 8, 0, 255], [0, 8, 0, 255]));
    add("a number behind a table with one color", withoutHint(withBits(20, 20, ...one, [0, 3], ...two, [1, 1], ...many(59, () => [0, 1]))), first([0, 0, 0, 0], [0, 8, 0, 255]), { sharp: "other" });
    add("each distance nearby", ...nearby());
    add("each length", ...lengths());
}

function extendedCases(add) {
    const p = noise(5, 3), picture = lossless(p), whole = still(p), head = vp8x(alpha, 5, 3);
    add("extended", riff(head, picture), whole);
    add("extended, without the flag for alpha", riff(vp8x(0, 5, 3), picture), whole, { sharp: "other" });
    add("extended, no alpha hint", riff(head, lossless(p, 0)), whole);
    add("all flags without their chunks", riff(vp8x(flags.icc | alpha | flags.exif | flags.xmp, 5, 3), picture), whole);
    for (const bit of [1, 64, 128]) add(`reserved flag ${bit}`, riff(vp8x(alpha | bit, 5, 3), picture), whole, { sharp: "refused" });
    add("reserved bytes behind the flags", riff(head.subarray(0, 9), Buffer.of(255, 255, 255), head.subarray(12), picture), whole);
    for (const more of ["\x07", "\x07\x07\x07\x07"]) add(`${more.length} more bytes in VP8X`, riff(vp8x(alpha, 5, 3, more), picture), whole, { libwebp: "refused", ffmpeg: "refused" });
    add("ALPH in front of a lossless picture", riff(head, chunk("ALPH", Buffer.alloc(16)), picture), whole, { sharp: "refused" });
    const others = [anim(), anmf([0, 0, 5, 3], 10, 0, lossless(noise(5, 3)))];
    add("chunks of an animation without its flag", riff(head, ...others, picture), whole, { sharp: "refused" });

    // Metadata
    const profile = icc(140), xmp = chunk("XMP ", Buffer.from("<x/>")), all = flags.icc | alpha | flags.exif;
    const both = still(p, { orientation: 3, profile: profile.subarray(8) });
    add("all metadata", riff(vp8x(all | flags.xmp, 5, 3), profile, picture, exif(3), xmp), both);
    add("all metadata without flags", riff(head, profile, picture, exif(3), xmp), both);
    add("metadata and unknown chunks in front", riff(vp8x(all, 5, 3), unknown, exif(3), profile, unknown, xmp, picture, unknown), both);
    add("metadata and unknown chunks in front of VP8X", riff(exif(3), unknown, xmp, vp8x(all, 5, 3), profile, exif(6), picture), both, { ...nobody, ffmpeg: "same" });
    const gray = icc(140, "GRAY"), broken = chunk("ICCP", Buffer.from("profile"));
    for (const [name, first] of [["for gray", gray], ["that is too short", broken]])
        add(`a profile ${name}`, riff(vp8x(flags.icc | alpha, 5, 3), first, picture), still(p, { profile: first.subarray(8, 8 + first[4]) }));
    add("two profiles", riff(vp8x(flags.icc | alpha, 5, 3), profile, icc(136), picture), still(p, { profile: profile.subarray(8) }));
    add("two profiles, and the first one is for gray", riff(vp8x(flags.icc | alpha, 5, 3), gray, profile, picture), still(p, { profile: gray.subarray(8) }));
    for (const n of many(9, i => i + 1))
        add(`orientation ${n}`, riff(vp8x(alpha | flags.exif, 5, 3), picture, exif(n, { mark: one(["", "Exif\0\0"]), big: often(50) })), still(p, { orientation: n < 9 ? n : 1 }));
    add("EXIF data that nobody can read", riff(vp8x(alpha | flags.exif, 5, 3), picture, chunk("EXIF", Buffer.from("II"))), whole);
    add("two EXIF chunks", riff(vp8x(alpha | flags.exif, 5, 3), picture, exif(3), exif(2)), still(p, { orientation: 3 }));
}

// ANMF chunks for a canvas of 5 x 3 pixels, and their steps
function randomFrames(count) {
    const all = many(count, () => {
        const w = between(1, 5), h = between(1, 3), place = [2 * some((5 - w >> 1) + 1), 2 * some((3 - h >> 1) + 1), w, h], bits = some(4), time = one([0, 1, 40, 1000]);
        // Most pixels are opaque or transparent.
        const picture = noise(w, h);
        picture.pixels.forEach((v, i) => { if (i % 4 === 3 && v % 3) picture.pixels[i] = v > 127 ? 255 : 0; });
        const behind = one([[], [unknown], [unknown, chunk("efgh", Buffer.alloc(0))]]);
        return [anmf(place, time, bits | some(64) << 2, lossless(picture), ...behind), [place, picture, !(bits & 2), bits & 1 ? "clear" : "keep", time]];
    });
    return [all.map(([frame]) => frame), all.map(([, step]) => step)];
}

// Only sharp and our package read these.
function animatedCases(add) {
    const p = noise(5, 3), q = noise(5, 3), small = noise(3, 2), canvas = [0, 0, 5, 3], refused = { sharp: "refused" };
    const head = vp8x(animation | alpha, 5, 3), long = 2 ** 24 - 1;
    add("one frame", riff(head, anim(), anmf(canvas, 70, 0, lossless(p))), film(5, 3, [[canvas, p, true, "keep", 70]], { plays: null }));
    add("one small frame", riff(head, anim(4), anmf([2, 0, 3, 2], long, 3, lossless(small))), film(5, 3, [[[2, 0, 3, 2], small, false, "clear", long]], { plays: 4 }));
    const [frames, steps] = randomFrames(12), profile = icc(140), xmp = chunk("XMP ", Buffer.from("<x>"));
    add("animation", riff(head, anim(65535), ...frames), film(5, 3, steps, { plays: 65535 }));
    add("everything between the chunks of an animation", Buffer.concat([riff(vp8x(animation | alpha | flags.icc | flags.exif, 5, 3), unknown, exif(5), profile, unknown,
        anim(1, "more"), unknown, frames[0], unknown, xmp, frames[1], unknown), Buffer.from("and more")]), film(5, 3, steps.slice(0, 2), { orientation: 5, profile: profile.subarray(8) }));

    const first = anmf(canvas, 40, 0, lossless(p)), two = [anim(1), first, anmf(canvas, 40, 2, lossless(q))];
    const both = [[canvas, p, true, "keep", 40], [canvas, q, false, "keep", 40]], result = film(5, 3, both);
    const withSecond = (...content) => riff(head, anim(1), first, anmf(canvas, 40, 2, ...content));
    add("animation without the flag for alpha", riff(vp8x(animation, 5, 3), ...two), result);
    add("metadata of an animation without flags", riff(head, profile, ...two, exif(2)), film(5, 3, both, { orientation: 2, profile: profile.subarray(8) }));
    for (const bit of [1, 64, 128]) add(`reserved flag ${bit} of an animation`, riff(vp8x(animation | alpha | bit, 5, 3), ...two), result, refused);
    add("more bytes in VP8X of an animation", riff(vp8x(animation | alpha, 5, 3, "more"), ...two), result);
    add("unknown chunk in front of a frame's picture", withSecond(unknown, lossless(q)), result, refused);
    add("ALPH in front of a frame's lossless picture", withSecond(chunk("ALPH", Buffer.alloc(16)), lossless(q)), result, refused);
    add("EXIF inside of a frame", riff(vp8x(animation | alpha | flags.exif, 5, 3), anim(1), first, anmf(canvas, 40, 2, lossless(q), exif(3)), exif(2)),
        film(5, 3, both, { orientation: 2 }));
    const blended = anmf(canvas, 40, 0, lossless(q, 0));
    add("a frame in front of others, without the alpha hint", riff(head, anim(1), first, blended), film(5, 3, [both[0], [canvas, q, true, "keep", 40]]));
    add("a single frame without the alpha hint", riff(head, anim(1), blended), film(5, 3, [[canvas, q, true, "keep", 40]]));
}

/* ---- Lossy pictures with alpha ---- */

// The data of an ALPH chunk with random values
function randomAlpha(w, h, method = one([0, 1, 1]), filter = some(4)) {
    const head = Buffer.of(method | filter << 2 | some(2) << 4);
    use(`alpha with method ${method} and filter ${filter}`);
    if (!method) return Buffer.concat([head, random.noise(w * h)]);
    const bits = new Bits();
    writeStream(bits, w, h, often(50));
    return Buffer.concat([head, bits.bytes()]);
}

// A rectangle that disappears cuts through the next two frames. Mix both
// kinds of pictures across the ends of rows and groups of 16 rows of alpha.
async function testMixed() {
    const files = [];
    for (let i = 0; i < 8; i++) {
        const w = [31, 32, 33, 47, 48, 49, 63, 65][i], h = [15, 16, 17, 31, 32, 33, 47, 49][i];
        const first = await lossy(w, h), second = await lossy(w, h);
        files.push(riff(vp8x(animation | alpha | flags.exif, w + 4, h + 4), anim(i ? 65535 : 0),
            anmf([0, 0, w + 4, h + 4], 17, 2, lossless(noise(w + 4, h + 4))),
            anmf([2, 2, w, h], 0, 1, chunk("ALPH", randomAlpha(w, h, i >> 2, i & 3)), first, unknown),
            anmf([0, 4, w, h], 1, 0, lossless(noise(w, h), 0)),
            anmf([4, 0, w, h], 37, 0, chunk("ALPH", randomAlpha(w, h, 1 - (i >> 2), 3 - (i & 3))), second),
            anmf([0, 0, w, h], 2 ** 24 - 1, 3, lossless(noise(w, h))), exif(i + 1)));
    }
    const [movies, demuxed, webp, png] = await Promise.all([defined(files), bySharp(files), oursMoving(files), oursAsPng(files)]);
    for (const [i, file] of files.entries()) {
        const movie = movies[i], { w, h, orientation } = movie, screens = screensOf(movie, true);
        const frames = png[i].error ? [] : readPng(png[i]);
        check(frames.length === screens.length, `missing pictures in APNG ${i}`, file);
        const alphaOnly = screensOf(movie);
        if (webp[i].file) webp[i].profile = await profileOf(webp[i].file);
        for (const [name, found] of [["sharp", demuxed[i]], ["ours", webp[i]]])
            check(judge(name, found, movie, alphaOnly) === "same", `${name} shows other alpha or timing for animation ${i}`, file);
        if (!demuxed[i] || webp[i].error) continue;
        let blends = 0;
        for (const [n, screen] of screens.entries()) {
            if (movie.steps[n].front) blends++;
            const wanted = turned(screen, w, h, orientation);
            // libwebp rounds chroma before RGB, and rounds mixtures down.
            check(near(screen, lights(demuxed[i].screens[n]), 3 + 2 * blends), `sharp shows other colors for ${i}/${n}`, file);
            for (const pixels of [webp[i].screens[n], frames[n]?.pixels])
                check(pixels && near(wanted, lights(pixels), 0.54 + blends), `our package shows other colors for ${i}/${n}`, file);
        }
    }
    console.log(`${files.length} animations mix lossy and lossless colors in WebP and APNG`);
}

async function lossyCases(add) {
    const picture = await lossy(5, 3), raw = random.noise(15), head = vp8x(alpha, 5, 3), plane = (first, more = "") => chunk("ALPH", Buffer.concat([Buffer.of(first), raw, Buffer.from(more)]));
    add("no alpha", riff(picture));
    add("alpha with a palette and a cache", riff(vp8x(alpha, 16, 16), cachedAlpha(16, 16), await lossy(16, 16, Buffer.alloc(3 * 16 * 16))));
    add("no alpha, but its flag", riff(head, picture));
    add("alpha without its flag", riff(vp8x(0, 5, 3), plane(4), picture), { sharp: "other" });
    add("unknown chunk behind alpha", riff(head, plane(4), unknown, picture), { sharp: "refused" });
    add("more bytes behind alpha", riff(head, plane(8, "more"), picture));
    for (const [name, bits] of [["preprocessing 2", 0x20], ["preprocessing 3", 0x30], ["reserved bit 6", 0x40], ["reserved bit 7", 0x80]])
        add(name, riff(head, plane(bits), picture), { ...nobody, ffmpeg: "same" });
    const frames = [anmf([0, 0, 5, 3], 40, 0, plane(4), picture), anmf([0, 0, 5, 3], 40, 2, picture, unknown)];
    add("alpha of a frame", riff(vp8x(animation | alpha, 5, 3), anim(1), ...frames));
    add("alpha of a frame without the flag", riff(vp8x(animation, 5, 3), anim(1), ...frames));
}

/* ---- Damaged files ----
 *
 * Each one breaks one rule. Behind it are those who read the file in spite of that. */

const everybody = ["libwebp", "sharp", "ffmpeg", "ours"], decoders = ["libwebp", "ffmpeg", "ours"], demuxers = ["sharp", "ours"];
const missing = "nothing is missing at the end", order = "the chunks are in the right order";
const onePicture = "there is one picture, and alpha at most once", onlyAlpha = "only alpha is in front of a picture";

async function damagedContainers(add) {
    const picture = lossless(noise(5, 3)), vp8 = await lossy(5, 3), plane = chunk("ALPH", Buffer.alloc(16)), head = vp8x(alpha, 5, 3), file = riff(picture);
    const resized = size => Buffer.concat([file.subarray(0, 4), Buffer.from(Uint32Array.of(size).buffer), file.subarray(8)]);
    add("cut", file.subarray(0, -3), missing);
    add("the largest size", resized(2 ** 32 - 1), "a RIFF file has at most 2^32 - 10 bytes", "ours");
    add("a size that is too small", resized(file.length - 12), missing, "ffmpeg");
    add("no chunk", riff(), "a file has a chunk");
    add("3 more bytes", riff(picture, Buffer.from("abc")), missing, ...decoders);
    add("no padding", riff(picture, noPadding), "a byte follows a chunk of an odd size", ...decoders);
    add("unknown chunk in front", riff(unknown, picture), "a file begins with VP8X or its picture", "ours", "ffmpeg");
    add("ALPH in front of a simple file", riff(plane, vp8), "a file begins with VP8X or its picture", "ours", "ffmpeg");
    add("short VP8X", riff(head.subarray(0, 4), Buffer.of(9, 0, 0, 0), head.subarray(8), picture), missing, "ffmpeg");
    add("two VP8X", riff(head, head, picture), "only the first chunk is VP8X", "libwebp", "ours");
    add("VP8X behind the picture", riff(picture, head), order, "libwebp", "ours", "sharp");
    add("large canvas", riff(vp8x(alpha, 1 << 16, 1 << 16), picture), "a canvas has less than 2^32 pixels");
    add("a profile behind the picture", riff(head, picture, icc(140)), order, ...everybody);
    add("ALPH behind the picture", riff(head, vp8, plane), order, ...decoders);
    add("two ALPH", riff(head, plane, plane, vp8), onePicture, ...decoders);
    add("ALPH and no picture", riff(head, plane), "alpha doesn't stand alone");
    add("no picture", riff(head, unknown), onePicture);
    add("two pictures", riff(picture, picture), onlyAlpha, ...everybody);
    add("two pictures behind VP8X", riff(head, picture, picture), onlyAlpha, ...decoders);
    add("small picture", riff(vp8x(alpha, 6, 3), picture), "a still picture fills the canvas", "ffmpeg");
}

function damagedAnimations(add) {
    const picture = lossless(noise(5, 3)), head = vp8x(animation | alpha, 5, 3), canvas = [0, 0, 5, 3], frame = anmf(canvas, 10, 0, picture);
    const withFrame = (place, ...content) => riff(head, anim(), anmf(place, 10, 0, ...content)), outside = "the pictures of an animation are in its frames";
    add("no ANIM", riff(head, frame), "an animation has one ANIM chunk");
    add("two ANIM", riff(head, anim(), anim(), frame), "an animation has one ANIM chunk", ...demuxers);
    add("short ANIM", riff(head, chunk("ANIM", Buffer.alloc(4)), frame), missing);
    add("no frame", riff(head, anim()), "an animation has frames");
    add("ANIM behind a frame", riff(head, frame, anim()), order, "ours");
    add("a profile behind ANIM", riff(head, anim(), icc(140), frame), order, ...demuxers);
    add("a picture behind the frames", riff(head, anim(), frame, picture), outside, "ours", "ffmpeg");
    add("only a still picture", riff(head, anim(), picture), outside, "ffmpeg");
    add("a frame outside", withFrame([2, 0, 5, 3], picture), "a frame is inside of the canvas");
    add("a frame of the wrong size", withFrame([0, 0, 4, 3], picture), "a frame has the size of its picture", ...demuxers);
    add("a frame without a picture", withFrame(canvas), onePicture);
    for (const [name, more] of [["a header", vp8x(alpha, 5, 3)], ["a profile", icc(140)], ["an animation", anim()], ["a frame", frame]])
        add(`${name} in a frame`, withFrame(canvas, more, picture), "a frame has nothing that belongs to the file", "ours");
    add("a frame with two pictures", withFrame(canvas, picture, picture), onlyAlpha, "ours");
    add("a short frame", riff(head, anim(), chunk("ANMF", Buffer.alloc(14))), missing);
    add("3 more bytes in a frame", withFrame(canvas, picture, Buffer.from("abc")), missing, "ours");
}

async function damagedAlpha(add) {
    const head = vp8x(alpha, 5, 3), vp8 = await lossy(5, 3), file = data => riff(head, chunk("ALPH", data), vp8);
    for (const method of [2, 3]) add(`alpha with method ${method}`, file(Buffer.of(method, ...Buffer.alloc(15))), "alpha is raw, or compressed like a lossless picture", "ffmpeg");
    add("short alpha", file(Buffer.alloc(15)), missing, "ffmpeg");
    add("empty alpha", file(Buffer.alloc(0)), missing);
}

// Most of these have a few black pixels, which take no bits.
function damagedPictures(add) {
    const picture = (w, h, { green = only(0), distances = only(0), before = [[0, 3]], behind = [] } = {}) =>
        withBits(w, h, ...before, ...green, ...black.slice(0, -4), ...distances, ...behind);
    const file = riff(lossless(noise(5, 3))), changed = (at, change) => file.map((v, i) => i === at ? change(v) : v);
    add("signature", changed(20, () => 0x2e), "lossless data begins with 0x2f");
    for (const version of [1, 4]) add(`version ${version}`, changed(24, v => v | version << 5), "version_number is 0");
    add("transform used twice", picture(4, 1, { before: [[0b101, 3], [0b101, 3], [0, 3]] }), "each transform is used only once");
    for (const bits of [0, 12, 15])
        add(`cache of ${bits} bits`, picture(4, 1, { before: [[0b10, 2], [bits, 4], [0, 1]] }), "color_cache_code_bits is a number from 1 to 11");
    for (const mode of [14, 16])
        add(`mode ${mode}`, picture(4, 4, { before: [[0b001, 3], [0, 3], [0, 1], ...only(mode), ...black, [0, 3]] }), "there are 14 prediction modes", "libwebp", "ours", "sharp");
    const alphabet = "the symbols of a prefix code belong to its alphabet", complete = "a prefix code is a complete binary tree", zeros = n => Array(n).fill(0);
    add("distance 40", picture(4, 1, { distances: only(40) }), alphabet, "ffmpeg");
    add("distances 0 and 200", picture(4, 1, { distances: only(0, 200) }), alphabet, ...everybody);
    add("no code", picture(4, 1, { distances: normal(zeros(40)) }), complete);
    add("a code that is missing", picture(4, 1, { distances: normal([1, 2, ...zeros(38)]) }), complete, "ffmpeg");
    add("a code too many", picture(4, 1, { distances: normal([1, 1, 1, ...zeros(37)]) }), complete);
    // Four lengths of codes for lengths: 17, 18, 0 and 1. Then a 1, and 18 with 127 more zeros than its 11.
    const behindAll = [[0, 1], [0, 4], [0, 3], [1, 3], [0, 3], [1, 3], [0, 1], [0b10, 2], [127, 7]];
    add("zeros behind the alphabet", picture(4, 1, { distances: behindAll }), "repeated lengths end inside of the alphabet");
    add("max_symbol", picture(4, 1, { distances: normal([1], 41) }), "max_symbol isn't larger than the alphabet");
    const green = normal([1, ...zeros(257), 1, ...zeros(21)]);          // 0 is black, and 1 a copy of 3 pixels
    const start = "a copy begins inside of the image", end = "a copy ends inside of the image";
    add("a copy from nowhere", picture(4, 1, { green, behind: [[1, 1]] }), start, "ffmpeg");
    add("a copy from the row above the first", picture(4, 2, { green, behind: [[0b10, 2]] }), start, "ffmpeg");
    add("a copy that is too long", picture(3, 1, { green, distances: only(1), behind: [[0b10, 2]] }), end, "ffmpeg");
    add("no bits for the pixels", picture(5, 5, { green: only(0, 1) }), missing);
}

/* ---- What encoders write ---- */

const randomSize = (most = 48) => {
    const long = between(1, 300), w = between(1, most), h = between(1, most);
    return one([[1, 1], [long, 1], [1, long], [w, h], [w, h], [w, h]]);
};

// A still picture or an animation from libwebp's encoder. Behind it is its last picture, or nothing if the file isn't
// lossless.
async function fromSharp() {
    const [w, h] = randomSize(), exact = often(70), screens = [pixels(random, w, h)], orientation = often(50) ? between(1, 8) : undefined;
    const count = often(40) ? between(2, 6) : 1;
    while (screens.length < count) {
        // Like most animations, this one changes only a part of each picture.
        const next = Buffer.from(screens.at(-1)), [x, y] = [some(w), some(h)], [across, down] = [between(1, w - x), between(1, h - y)], part = pixels(random, across, down);
        for (let i = 0; i < down; i++) part.copy(next, 4 * (w * (y + i) + x), 4 * across * i, 4 * across * (i + 1));
        screens.push(next);
    }
    let image = sharp(Buffer.concat(screens), { raw: { width: w, height: h * count, channels: 4, pageHeight: h } });
    if (orientation) image = image.withMetadata({ orientation });
    const file = await image.webp({ lossless: exact, quality: one([1, 30, 75, 100]), effort: some(7), ...!exact && { alphaQuality: one([0, 50, 100]) },
        ...count > 1 && { delay: many(count, () => between(1, 500)), loop: one([0, 1, 7]), minSize: often(50), mixed: !exact && often(50) } }).toBuffer();
    return { file, last: exact && { w, h, pixels: screens.at(-1) }, orientation };
}

/* ---- Random changes ---- */

// The same file with a random fault, or with something unusual
function change(file) {
    const parts = chunks(file.subarray(12)), kind = some(parts.length > 1 ? 6 : 5), i = some(parts.length);
    if (kind < 3) {
        // The first bytes of a file and of its chunks decide the most.
        const changed = Buffer.from(file);
        for (let times = one([1, 1, 2, 5]); times--;) changed[some(Math.min(file.length, one([40, 80, file.length])))] ^= 1 << some(8);
        return changed;
    }
    if (kind === 3) {
        const others = [parts[i], ["ALPH", Buffer.alloc(9)], ["EXIF", exif(5).subarray(8)], ["ICCP", icc(136).subarray(8)], ["none", Buffer.alloc(0)]];
        parts.splice(some(parts.length + 1), 0, one(others));
    }
    if (kind === 4) parts[i] = [parts[i][0], parts[i][1].subarray(0, some(parts[i][1].length + 1))];
    if (kind === 5) parts.splice(i, 1);
    return riff(...parts.map(([name, data]) => chunk(name, data)));
}

// A change of the size can make a picture that takes too long, or too much memory. For each chunk: the place of the width in
// its data, how many bits it takes, and how many of them count. The height follows.
const places = { VP8X: [4, 24, 24], "VP8 ": [6, 16, 14], VP8L: [1, 14, 14] };
const huge = file => [...file.toString("latin1").matchAll(/VP8X|VP8 |VP8L/g)].some(({ 0: name, index }) => {
    const [at, bits, counting] = places[name], data = Buffer.alloc(8), side = n => Number(n % 2n ** BigInt(counting)) + 1;
    file.subarray(index + 8 + at, index + 14 + at).copy(data);
    const both = data.readBigUInt64LE();
    return side(both) * side(both >> BigInt(bits)) > 10000;
});

// The reasons why libwebp or ffmpeg shows another picture than the definition, or none
function known(file) {
    const reasons = [], parts = chunks(file.subarray(12, 8 + file.readUInt32LE(4))), head = parts.find(([name]) => name === "VP8X")?.[1] ?? Buffer.alloc(10);
    const animated = moving(file), frames = animated ? parts.filter(([name]) => name === "ANMF").map(([, data]) => chunks(data.subarray(16))) : [parts];
    const pictures = frames.flat(), outside = parts.map(([name]) => name), inside = animated ? pictures.map(([name]) => name) : [], all = [...outside, ...inside];
    const add = (holds, reason) => holds && reasons.push(reason);
    add(pictures.some(([name, data]) => name === "VP8L" && !(data[4] & 16)), "the alpha hint decides");
    add(pictures.some(([name, data]) => name === "ALPH" && data[0] >> 5), "ALPH has bits that a decoder shall ignore");
    add(!["VP8X", "VP8 ", "VP8L"].includes(outside[0]), "another chunk in front of VP8X");
    add(head.length > 10, "VP8X is longer");
    for (const [name, flag] of [["EXIF", flags.exif], ["ICCP", flags.icc]])
        add(all.filter(other => other === name).length > 1 || animated && (inside.includes(name) || outside.includes(name) && !(head[0] & flag)), `another ${name} chunk counts`);
    add(animated && head[0] & 0xc1, "a reserved flag of an animation");
    add(animated && frames.some(([first]) => !["ALPH", "VP8 ", "VP8L"].includes(first[0])), "another chunk in front of a frame's picture");
    add(inside.includes("ALPH") && inside.includes("VP8L"), "ALPH in front of a frame's lossless picture");
    return reasons;
}

/* ---- The tests ---- */

const text = value => JSON.stringify(value).slice(0, 300);
// The verdicts that nobody expects
const unlike = (verdict, others = {}) => Object.fromEntries(Object.entries(verdict).filter(([name, found]) => found !== (others[name] ?? "same")));
const same = (verdict, others) => !Object.keys(unlike(verdict, others)).length;

// Lossless pictures and alpha from the writer. libwebp has to agree about all of them. ffmpeg has two faults.
async function testRandom(count) {
    const files = [], doubts = [];
    for (let i = 0; i < count; i++) {
        const faults = () => (used.get(emptyCache) ?? 0) + (used.get(bundled) ?? 0), before = faults(), [w, h] = randomSize(64);
        files.push(i % 4 ? riff(chunk("VP8L", randomPicture(w, h))) : riff(vp8x(alpha, w, h), chunk("ALPH", randomAlpha(w, h)), await lossy(w, h)));
        doubts.push(faults() > before);
    }
    let faults = 0;
    (await verdicts(files)).forEach(({ movie, verdict }, i) => {
        if (doubts[i] && verdict.ffmpeg === "other") {
            delete verdict.ffmpeg;
            faults++;
        }
        check(movie.steps && same(verdict), `a random file: ${movie.steps ? text(verdict) : reason(movie)}`, files[i]);
    });
    console.log(`${count} random files show the same everywhere, apart from ${faults} where ffmpeg has a fault`);
}

async function testValid() {
    const cases = [], add = (name, file, want, others = {}) => cases.push({ name, file, want, others });
    [simpleCases, extendedCases, animatedCases].forEach(some => some(add));
    await lossyCases((name, file, others) => add(name, file, null, others));
    (await verdicts(cases.map(({ file }) => file))).forEach(({ movie, verdict }, i) => {
        const { name, file, want, others } = cases[i], wrong = want ? Object.keys(movie).filter(key => !isDeepStrictEqual(movie[key], want[key])) : [];
        check(movie.steps && !wrong.length, `${name}: the definition says ${text(Object.fromEntries(wrong.map(key => [key, movie[key]])))}`, file);
        check(!movie.steps || same(verdict, others) && Object.keys(others).every(other => other in verdict), `${name}: ${text(verdict)}`, file);
    });
    console.log(`${cases.length} chosen files have what they should have`);
}

// Valid files can have so many groups of codes that a program needs too much memory or time. Which ones does
// native/proofs/Spec/Limits.lean mean? Our package has to read all others, and to refuse those that are far above the limits.
async function testGroups() {
    const cases = [];
    const add = (name, small, across, down, group) => {
        const [w, h] = [4 * across, 4 * down], groups = many(across * down, i => group(i % across, Math.floor(i / across))), { data, picture } = withGroups(w, h, groups);
        cases.push({ name, small, picture, file: riff(chunk("VP8L", data)) });
        return [w, h, groups];
    };
    add("320 groups in a line", true, 320, 1, x => x);
    const wide = add("1000 groups in a line", false, 1000, 1, x => x);
    add("1000 groups in 4 lines", true, 250, 4, (x, y) => 250 * y + x);
    const some = add("300 of 900 groups in each of 13 lines", true, 300, 13, (x, y) => (300 * y + x) % 900);
    const long = add("300 of 900 groups in each of 16 lines", false, 300, 16, (x, y) => (300 * y + x) % 900);
    add("320 groups in each of 16 lines", true, 320, 16, x => x);
    for (const [name, size] of [["in alpha", wide], ["in many lines of alpha", long]]) {
        const [w, h] = size, plane = chunk("ALPH", Buffer.concat([Buffer.of(1), alphaWithGroups(...size)]));
        cases.push({ name, small: false, file: riff(vp8x(alpha, w, h), plane, await lossy(w, h)) });
    }
    const [w, h] = wide, frame = [chunk("VP8L", withGroups(...wide).data)];
    cases.push({ name: "in a frame", small: false, file: riff(vp8x(animation, w, h), anim(), anmf([0, 0, w, h], 40, 0, lossless(solid(w, h, 1, 2, 3, 255))), anmf([0, 0, w, h], 40, 0, ...frame)) });
    // All pictures of a file count together.
    const [w2, h2] = some, first = chunk("ALPH", Buffer.concat([Buffer.of(1), alphaWithGroups(...some)]));
    cases.push({ name: "in two frames together", small: false, file: riff(vp8x(animation | alpha, w2, h2), anim(), anmf([0, 0, w2, h2], 40, 0, first, await lossy(w2, h2)), anmf([0, 0, w2, h2], 40, 0, chunk("VP8L", withGroups(...some).data))) });
    // Without the flag for animations, a frame doesn't matter.
    const simple = solid(w, h, 1, 2, 3, 255);
    cases.push({ name: "in a frame that isn't shown", small: true, picture: simple, file: riff(vp8x(0, w, h), anmf([0, 0, w, h], 40, 0, ...frame), lossless(simple)) });
    const files = cases.map(({ file }) => file), [right, own] = await Promise.all([sure(files), ours(files)]);
    cases.forEach(({ name, small, picture, file }, i) => {
        check(right[i] === small, `${name}: the definition says ${text(right[i])}`, file);
        check(small ? own[i].pixels && Buffer.compare(own[i].pixels, picture.pixels) === 0 : own[i].error === "LIMIT_EXCEEDED", `${name}: our package says ${own[i].error ?? "other pixels"}`, file);
    });
    console.log(`${cases.length} files with many groups of codes are read or refused as they should be`);
}

async function testDamaged() {
    const cases = [], add = (name, file, rule, ...readers) => cases.push({ name, file, rule, readers });
    for (const some of [damagedContainers, damagedAnimations, damagedAlpha, damagedPictures]) await some(add);
    (await verdicts(cases.map(({ file }) => file))).forEach(({ movie, verdict }, i) => {
        const { name, file, rule, readers } = cases[i], found = Object.keys(verdict).filter(other => verdict[other] === "read");
        check(movie.damaged === rule, `${name}: the definition says ${text(movie)}`, file);
        check(isDeepStrictEqual(new Set(found), new Set(readers)), `${name}: is read by ${found.join(", ")}`, file);
    });
    console.log(`${cases.length} files break a single rule`);
}

// sharp and our package write files, and everybody has to find the same pictures in them.
async function testEncoders(count) {
    const theirs = await Promise.all(many(count, fromSharp)), sizes = [...many(count, () => randomSize(64)), [2000, 1], [1, 2000]];
    const stills = sizes.map(([w, h]) => ({ w, h, pixels: pixels(random, w, h) }));
    const moving = many(count >> 1, () => randomMovie(random, between(2, 6)));
    const own = await each([...theirs.map(({ file }) => file), ...stills.map(picture => pngFile({ ...picture, frames: [picture] })), ...moving.map(pngFile)],
        async source => Buffer.from((await convert(source, { format: "webp", quality: 100 })).data));
    const files = [...theirs.map(({ file }) => file), ...own];
    const lasts = [...theirs.map(({ last, orientation }) => last && { ...last, orientation }), ...theirs.map(({ last, orientation }) => last && { ...last, turned: orientation }), ...stills];
    let animations = 0;
    (await verdicts(files)).forEach(({ movie, screens, verdict }, i) => {
        check(movie.steps && same(verdict, {}), `a file of an encoder: ${movie.steps ? text(verdict) : reason(movie)}`, files[i]);
        if (!movie.steps) return;
        animations += screens.length > 1;
        const last = lasts[i];
        if (!last) return;
        const want = turned(lights(last.pixels), last.w, last.h, last.turned ?? 1);
        check(movie.orientation === (last.orientation ?? 1) && near(screens.at(-1), want), "a file of an encoder has other pixels than its source", files[i]);
    });
    console.log(`${files.length} files of encoders show the same everywhere, ${animations} of them are animations`);
}

// Files with random changes. Our package has to show what the definition says. Others need a known reason not to.
async function testChanges(count) {
    const p = noise(5, 3), left = { w: 3, h: 3, pixels: Buffer.concat(many(3, y => p.pixels.subarray(20 * y, 20 * y + 12))) }, plane = chunk("ALPH", Buffer.concat([Buffer.of(5), random.noise(15)]));
    const metadata = flags.icc | alpha | flags.exif, head = vp8x(metadata, 5, 3), animated = [vp8x(animation | metadata, 5, 3), icc(140), anim(3)];
    const second = anmf([2, 0, 3, 3], 40, 1, lossless(left));
    const sources = [riff(lossless(p)), await sharp(pixels(random, 9, 7), { raw: { width: 9, height: 7, channels: 4 } }).webp({ lossless: true }).toBuffer(),
        riff(chunk("VP8L", randomPicture(6, 4))), riff(head, icc(140), lossless(p), exif(3)), riff(head, icc(140), plane, await lossy(5, 3), exif(3)),
        riff(...animated, anmf([0, 0, 5, 3], 40, 2, lossless(p)), second, exif(6)), riff(...animated, anmf([0, 0, 5, 3], 40, 2, plane, await lossy(5, 3)), second)];
    const files = many(count, () => change(one(sources))).filter(file => file.toString("latin1", 0, 4) === "RIFF" && file.toString("latin1", 8, 12) === "WEBP" && !huge(file));
    const notes = new Map();
    (await verdicts(files)).forEach(({ movie, verdict }, i) => {
        const kind = movie.steps ? "(valid)" : reason(movie), note = notes.get(kind) ?? { files: 0, libwebp: 0, sharp: 0, ffmpeg: 0, ours: 0 };
        note.files++;
        for (const [name, found] of Object.entries(verdict)) note[name] += ["same", "read"].includes(found);
        notes.set(kind, note);
        // sharp has more reasons: the flag for alpha, and unknown chunks.
        const strange = movie.steps ? unlike({ ...verdict, sharp: "same" }) : {};
        check(!strange.ours && (!Object.keys(strange).length || known(files[i]).length), `there is no known reason for ${text(strange)}`, files[i]);
    });
    console.log(`${files.length} files have random changes. How many of them does everybody read?`);
    for (const [kind, note] of [...notes].sort((a, b) => b[1].files - a[1].files)) console.log(`  ${Object.entries(note).map(([name, n]) => `${name} ${String(n).padStart(4)}`).join(", ")}: ${kind}`);
}

const start = performance.now(), passed = () => console.log(`  ${((performance.now() - start) / 1000).toFixed(1)} s`);
for (const test of [() => testRandom(800), testValid, testGroups, testDamaged, () => testEncoders(200), () => testChanges(3200), testMixed, testFar]) {
    await test();
    if (process.env.TIMES) passed();
}

// Everything that the writer has to use
const features = [...many(14, i => `mode ${i}`), ...many(11, i => `cache of ${i + 1} bits`), ...many(4, i => `transform ${i}`), ...many(8, i => `alpha with method ${i >> 2} and filter ${i & 3}`),
    "several groups", "color from the cache", "copy from far away", "copy from nearby", "overlapping copy", emptyCache, bundled];
for (const feature of features) check(used.get(feature), `no file has this: ${feature}`);
finish();
