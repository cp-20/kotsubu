// JPEG files: do native/proofs/Spec/Jpeg.lean, libjpeg-turbo, ffmpeg and our package read the same?
//
// Most files come from writers/jpeg.mjs, which can use everything that ITU-T T.81 allows, others from the encoders of
// libjpeg-turbo, mozjpeg (in sharp), ffmpeg and our package. For all valid ones, libjpeg has to read the levels that the
// definition means. Its samples and those of ffmpeg are close to the exact ones, and so are the colors of our package.
//
// Other files break a single rule each, or have random changes. Our package has to show the right colors of all valid ones.
import { readFileSync, readdirSync } from "node:fs";
import { isDeepStrictEqual } from "node:util";
import sharp from "sharp";
import { convert } from "../../../dist/lite-node.mjs";
import { profileWith, saysSame } from "../../../test/properties/profiles.mjs";
import * as libjpeg from "./libjpeg.mjs";
import { check, defined, each, encoded, exact, ffmpegPlanes, finish, ours, reason, reasons, turned } from "./programs.mjs";
import { many, pngFile, readPng } from "./sources.mjs";
import { adobe, apart, behind, byHand, bytes, changed, exif, fixedFile, fixedPicture, icc, jfif, progression, progressiveScans, put, random, randomFile,
    replaced, samplesOf, segment, sequentialScans, split, stepsSegment, together } from "./writers/jpeg.mjs";

const { some, one, between, often } = random;

/* ---- What the definition means ----
 *
 * A photo is what native/proofs/Show.lean prints about a JPEG file. */

const photoOf = movie => movie.steps?.[0].photo;

// The space of its colors, and whether the amounts of ink are inverted
function spaceOf(photo) {
    const [kind, inverted] = photo.space.replace("Kotsubu.Spec.Space.", "").split(" ");
    return { kind, inverted: inverted === "true" };
}
const largest = ({ components }) => ["across", "down"].map(side => Math.max(...components.map(c => c[side])));

// The samples of each component from 0 to 255: { w, h, samples, far }. Before samples are clamped, they are at most `far` times
// the whole range away from its middle, for each square of 8 × 8 samples.
function planesOf(photo) {
    const [across, down] = largest(photo);
    return photo.components.map(c => {
        const far = c.levels.map(levels => Math.max(...samplesOf(levels.map((level, i) => level * c.steps[i])).map(Math.abs)) / 2 ** photo.bits);
        return { w: Math.ceil(photo.w * c.across / across), h: Math.ceil(photo.h * c.down / down), samples: Float64Array.from(c.samples, exact), far, columns: c.squares[0] };
    });
}

// Is this sample in a square whose samples aren't that far from the middle? Decoders round, and this can be a little more.
const usual = ({ far, columns }, x, y, most) => far[columns * (y >> 3) + (x >> 3)] <= most - 1 / 128;

const clamp = value => Math.min(255, Math.max(0, value));
function fromYcc(y, cb, cr) {
    const r = y + 1.402 * (cr - 128), b = y + 1.772 * (cb - 128);
    return [r, (y - 0.299 * r - 0.114 * b) / 0.587, b].map(clamp);
}

// The color of samples (Space.light in Files.lean)
function colorOf({ kind, inverted }, [a, b, c, k]) {
    if (kind === "gray") return [a, a, a];
    if (kind === "rgb") return [a, b, c];
    if (kind === "ycc") return fromYcc(a, b, c);
    const inks = kind === "ycck" ? fromYcc(a, b, c).map(v => 255 - v) : [a, b, c];
    return inks.map(ink => inverted ? ink * k / 255 : (255 - ink) * (255 - k) / 255);
}

// The samples of a component for all pixels. They are repeated, or change smoothly if there is one for two pixels (`enlarged` in
// Colors.lean).
function enlarge(photo, i, plane, smooth) {
    const [across, down] = largest(photo), c = photo.components[i], { w, h, samples } = plane;
    const near = (i, times, n) => {
        const at = Math.floor(i / times);
        return smooth && times === 2 ? [[at, 3 / 4], [Math.min(n - 1, Math.max(0, i % 2 ? at + 1 : at - 1)), 1 / 4]] : [[at, 1]];
    };
    const columns = many(photo.w, x => near(x, across / c.across, w)), full = new Float64Array(photo.w * photo.h);
    for (let y = 0; y < photo.h; y++)
        for (const [row, part] of near(y, down / c.down, h))
            for (let x = 0; x < photo.w; x++) for (const [column, more] of columns[x]) full[photo.w * y + x] += part * more * samples[w * row + column];
    return full;
}

// How far the pixels of our package are away. A decoder may enlarge each component smoothly or not.
function colorsDistance(photo, planes, orientation, { pixels }) {
    const [across, down] = largest(photo), space = spaceOf(photo), count = photo.w * photo.h;
    const ways = planes.map((plane, i) => {
        const c = photo.components[i], plain = enlarge(photo, i, plane, false);
        return across / c.across === 2 || down / c.down === 2 ? [plain, enlarge(photo, i, plane, true)] : [plain];
    });
    const places = turned(many(count, i => i), photo.w, photo.h, orientation);
    const farthest = chosen => places.reduce((most, from, to) =>
        colorOf(space, chosen.map(plane => plane[from])).reduce((most, value, j) => Math.max(most, Math.abs(value - pixels[4 * to + j])), most), 0);
    return Math.min(...ways.reduce((all, some) => all.flatMap(chosen => some.map(way => [...chosen, way])), [[]]).map(farthest));
}

/* ---- What programs read ---- */

// The first difference to what libjpeg or the writer say, or null
function difference(photo, other) {
    for (const name of ["w", "h", "bits", "baseline", "progressive", "scans"])
        if (name in other && photo[name] !== other[name]) return `${name}: ${photo[name]}, ${other[name]}`;
    if (photo.components.length !== other.components.length) return "the number of components";
    for (const [i, c] of other.components.entries())
        for (const name in c) if (!isDeepStrictEqual(photo.components[i][name], c[name])) return `${name} of component ${i}`;
    return null;
}

// How far libjpeg's samples are away. It repeats those of smaller components.
function libjpegDistance(photo, planes, file) {
    const [across, down] = largest(photo), n = planes.length, samples = libjpeg.samples(file, photo.w * photo.h * n), range = 255 / (2 ** photo.bits - 1);
    if (!samples) return Infinity;
    let farthest = 0;
    planes.forEach((plane, i) => {
        const c = photo.components[i];
        for (let y = 0; y < photo.h; y++)
            for (let x = 0; x < photo.w; x++) {
                const column = Math.floor(x * c.across / across), row = Math.floor(y * c.down / down);
                if (usual(plane, column, row, 2)) farthest = Math.max(farthest, Math.abs(samples[n * (photo.w * y + x) + i] * range - plane.samples[plane.w * row + column]));
            }
    });
    return farthest;
}

// ffmpeg steps over the marker right behind a short scan, if there are no fill bytes. Then it looks for the next one in the
// contents of this segment. Is there something that looks like one?
function looksLikeMarker(file) {
    const text = file.toString("latin1");
    for (let at = 2, scan = false; ;) {
        while (file[at + 1] === 255) at++;
        const marker = file[at + 1];
        if (at + 4 > file.length || marker === 0xd9) return false;
        const end = at + 2 + file.readUInt16BE(at + 2);
        if (scan && marker !== 0xda && /\xff[\xc0-\xfe]/.test(text.slice(at + 4, end))) return true;
        scan = marker === 0xda;
        at = scan ? end + text.slice(end).search(/\xff+[^\0\xd0-\xd7\xff]/) : end;
        if (at < end) return false;
    }
}

// Can ffmpeg read such a file? It keeps the products of levels and steps in 16 bits, and uses these for the next square. If a
// component has the identifier 255, it takes this byte in the header of a scan for a marker. While it looks for the size, it
// takes FF and one of the bytes C0 to C3 and F7 for the header of the picture, also inside of other segments. It refuses a
// file with more than four squares of 8 × 8 pixels for each byte, which a picture with nothing on it can have.
function forFfmpeg(file, photo) {
    const text = file.toString("latin1");
    return Math.ceil(photo.w / 8) * Math.ceil(photo.h / 8) <= 4 * file.length && !looksLikeMarker(file) && photo.bits === 8 && photo.components.every(({ levels, steps }) => levels.every(square => square.every((level, i) => Math.abs(level * steps[i]) < 2 ** 15)))
        && !/\xff\xda\0.(?:[\1-\4]|[\2-\4]..|[\3\4].{4}|\4.{6})\xff/s.test(text) && text.match(/\xff[\xc0-\xc3\xf7]/g).length === 1;
}

// Its messages about faults. It says that something is missing if refinements are, and overlooks EOI behind fill bytes. Its
// complaints about segments of applications don't matter for the picture. SAR is the shape of pixels, which JFIF has.
const faults = /^\[mjpeg @ \w+\] (?!component . is incomplete|EOI missing|ignoring invalid SAR|.*(?:APP|ICC)).*/m;

// How far ffmpeg's samples are away, or null if it doesn't have the planes of this kind. It can't show samples that are twice as
// far from the middle as black and white.
function ffmpegDistance(photo, planes, { kind, planes: found }) {
    const { kind: meaning, inverted } = spaceOf(photo);
    if (planes.reduce((sum, { samples }) => sum + samples.length, 0) !== found?.length) return null;
    let lists = planes.map(({ samples }) => samples);
    if (kind === "gbrap" && meaning === "cmyk") {
        // ffmpeg mixes these inks. It goes by their names, if there is no Adobe segment.
        lists = [...lists.slice(0, 3).map(list => list.map((ink, i) => ink * lists[3][i] / 255)), lists[3].map(() => 255)];
    } else if (inverted) return null;
    const names = ["gbrp", "gbrap"].includes(kind) ? [1, 2, 0, 3] : [0, 1, 2, 3];
    let farthest = 0, at = 0;
    for (const i of names.slice(0, lists.length)) {
        const plane = planes[i], list = lists[i];
        list.forEach((value, j) => {
            const x = j % plane.w, y = Math.floor(j / plane.w), all = kind === "gbrap" ? planes : [plane];
            if (all.every(plane => usual(plane, x, y, 1))) farthest = Math.max(farthest, Math.abs(found[at + j] - value));
        });
        at += list.length;
    }
    return farthest;
}

/* ---- Comparisons ---- */

// libjpeg has these warnings for valid files, too.
const warnings = /^(Warning: unknown JFIF|Unknown Adobe|Invalid SOS)/;
// How far samples and colors may be away. Contract.lean allows almost 5 levels: 1 for each sample, and 2 for what follows from
// these. Our package is closer. When ffmpeg mixes inks, it rounds two samples, and then rounds down.
const most = { libjpeg: 2.2, ffmpeg: 2.2, ours: 3 };

// All programs have to read the same in these files.
async function checkValid(kind, files, { movies, ask = () => true, nameOf = i => i } = {}) {
    movies ??= await defined(files);
    const valid = [...files.keys()].filter(i => {
        const good = photoOf(movies[i]) && movies[i].sound;
        check(good, `${kind}: ${nameOf(i)}: the definition refuses it: ${reason(movies[i])}`, files[i]);
        return good;
    });
    const asked = valid.filter(i => ask(files[i]) && forFfmpeg(files[i], photoOf(movies[i])));
    const [own, frames] = await Promise.all([ours(valid.map(i => files[i])), ffmpegPlanes(asked.map(i => files[i]), "jpeg_pipe", faults)]);
    const farthest = { libjpeg: 0, ffmpeg: 0, ours: 0 }, count = { libjpeg: valid.length, ffmpeg: 0, ours: valid.length };
    const compare = (program, distance, i) => {
        farthest[program] = Math.max(farthest[program], distance);
        check(distance <= most[program], `${kind}: ${nameOf(i)}: ${program} is ${distance.toFixed(2)} away`, files[i]);
    };
    valid.forEach((i, n) => {
        const file = files[i], photo = photoOf(movies[i]), planes = planesOf(photo), theirs = libjpeg.levels(file), wrong = theirs.error ?? difference(photo, theirs);
        check(!wrong, `${kind}: ${nameOf(i)}: libjpeg reads something else: ${wrong}`, file);
        check(theirs.warnings.every(text => warnings.test(text)), `${kind}: ${nameOf(i)}: libjpeg warns: ${theirs.warnings}`, file);
        // libjpeg chooses the colors at the first scan. So it doesn't see Adobe's segment behind it, which T.872 allows. It also
        // takes other segments whose names begin with Adobe.
        const { kind: space, inverted } = spaceOf(photo), text = file.toString("latin1"), other = text.includes("Adobe\0", text.indexOf("\xff\xda")) || /Adobe[^\0]/.test(text);
        check(other || space === theirs.space && (!["cmyk", "ycck"].includes(space) || inverted === theirs.adobe), `${kind}: ${nameOf(i)}: libjpeg has other colors: ${theirs.space}, not ${photo.space}`, file);
        compare("libjpeg", libjpegDistance(photo, planes, file), i);
        const frame = frames[asked.indexOf(i)] ?? {};
        // It doesn't have all kinds of planes, and wants all codes that the header of a scan names, also if the scan doesn't need them.
        check(!frame.fault || /Pixel format \w+ bits:\d+ is not implemented|ac\/dc index out of range/.test(frame.fault), `${kind}: ${nameOf(i)}: ffmpeg says ${frame.fault}`, file);
        const distance = frame.planes ? ffmpegDistance(photo, planes, frame) : null;
        if (distance !== null) {
            count.ffmpeg++;
            compare("ffmpeg", distance, i);
        }
        if (own[n].error) check(false, `${kind}: ${nameOf(i)}: our package says ${own[n].error}`, file);
        else compare("ours", colorsDistance(photo, planes, movies[i].orientation, own[n]), i);
    });
    return `${files.length} ${kind} with the levels of libjpeg. The farthest samples and colors: ${Object.keys(most).map(name => `${farthest[name].toFixed(2)} for ${count[name]} of ${name}`).join(", ")}`;
}

/* ---- Files of the writer ---- */

const size = side => [between(1, side), between(1, side)];

async function testRandom(count, drawn) {
    // Some are very wide, for long runs of squares without levels.
    const made = many(count, i => randomFile(...i % 50 ? size(40) : [between(500, 2999), between(1, 8)], drawn)), files = made.map(({ file }) => file);
    const movies = await defined(files);
    movies.forEach((movie, i) => {
        const wrong = photoOf(movie) && difference(photoOf(movie), made[i].want);
        check(!wrong, `the definition doesn't read what was written: ${wrong}`, files[i]);
    });
    return checkValid(drawn ? "random files with pictures" : "random files with any levels", files, { movies });
}

// A picture with waves, an edge and some noise: { w, h, rgb }
function drawing(w, h) {
    const [a, b, c, d] = many(4, () => many(3, () => some(1000) / 1000));
    const rgb = Buffer.from(many(3 * w * h, i => {
        const at = Math.floor(i / 3), x = at % w, y = Math.floor(at / w), j = i % 3;
        return clamp(Math.round(128 + 80 * Math.sin(a[j] * x + b[j] * y) + (c[j] * x > d[j] * y ? 40 : -40) + between(-8, 8)));
    }));
    return { w, h, rgb };
}

// Valid files that programs seldom write, by what is special
function oddFiles() {
    const color = fixedPicture([[2, 2], [1, 1], [1, 1]]), { steps } = color;
    const baseline = fixedFile(color, 0, together), extended = fixedFile(color, 1, apart(3)), progressive = fixedFile(color, 2, progression);
    const all = [0, 63, 0, 0], dc = [0, 0, 0, 0], zero = [0, 0, ""], zeros = [1, 0xf0, ""], end = [1, 0, ""];
    const { w, h, rgb } = drawing(40, 24), typical = split(libjpeg.encoded({ w, h, count: 3, samples: rgb }, { space: "ycc", quality: 75, factors: [[2, 2], [1, 1], [1, 1]] }));
    const comment = segment(0xfe, "text"), empty = segment(0xfe), inks = fixedFile(fixedPicture(Array(4).fill([1, 1])), 0, apart(4));
    // All tables in a single segment
    const merged = (file, marker) => {
        const list = split(file), tables = list.filter(part => part[1] === marker), first = list.indexOf(tables[0]);
        return bytes(...list.flatMap((part, i) => part[1] !== marker ? [part] : i === first ? [segment(marker, ...tables.map(table => table.subarray(4)))] : []));
    };
    const single = (factors, options) => fixedFile(fixedPicture(factors, options), 0, together);
    return {
        "tables in a common segment": merged(merged(baseline, 0xdb), 0xc4),
        "segments without content": behind(baseline, 0xd8, bytes(empty, segment(0xdb), segment(0xc4), segment(0xe1))),
        "fill bytes in front of all markers": bytes(typical[0], ...typical.slice(1).flatMap(part => [Buffer.from([255, 255]), part])),
        "fill bytes in front of restart markers": Buffer.from(fixedFile(color, 0, together, 1).toString("latin1").replace(/(?=\xff[\xd0-\xd7])/g, "\xff\xff"), "latin1"),
        "runs of 16 zeros in front of the end of a square": byHand(0, [[all, [zero, zeros, zeros, zeros, end]]]),
        "the same in a later scan": byHand(2, [[dc, [zero]], [[1, 63, 0, 1], [[1, 1, "1"], end]], [[1, 63, 1, 0], [[1, 0xf0, "1"], zeros, end]]]),
        "the same for bits that no level has": byHand(2, [[dc, [zero]], [[1, 63, 0, 13], [end]], ...many(13, i => [[1, 63, 13 - i, 12 - i], [zeros, end]])]),
        "comments and segments of applications between scans": behind(progressive, 0xda, bytes(comment, jfif)),
        "tables and comments behind the last scan": behind(baseline, 0xda, bytes(comment, stepsSegment(0, steps[1]), empty)),
        "a comment behind a scan ends like the marker of another segment": behind(progressive, 0xda, segment(0xfe, 255, 0xdb)),
        "other files behind EOI": bytes(baseline, baseline, Buffer.alloc(99)),
        "the height again behind the first scan": behind(extended, 0xda, segment(0xdc, 0, 24)),
        "typical codes aren't in the file": bytes(...typical.filter(part => part[1] !== 0xc4)),
        "a scan names codes that aren't there, but doesn't need them": replaced(progressive, 0xda, part => put(6, part[6] | 3)(part)),
        "the same steps again before a later scan": behind(progressive, 0xda, stepsSegment(0, steps[0])),
        "other steps before the first scan of another component": behind(extended, 0xda, stepsSegment(1, Array(64).fill(9))),
        "steps with 16 bits in a progressive file with 8 bits": replaced(progressive, 0xdb, () => stepsSegment(0, steps[0], true)),
        "a restart interval of 0": behind(baseline, 0xc0, segment(0xdd, 0, 0)),
        "a restart interval longer than the scan": behind(baseline, 0xc0, segment(0xdd, 255, 255)),
        "Se is 0 instead of 63": replaced(baseline, 0xda, put(12, 0)),
        // The squares behind the edges also have such levels, although nobody sees them.
        "all bits of the first levels, one after the other": fixedFile(color, 2, [[[0, 1, 2], 0, 0, 0, 13], ...many(13, i => [[0, 1, 2], 0, 0, 13 - i, 12 - i]), ...many(3, i => [[i], 1, 63, 0, 0])]),
        "a sample is for 3 × 4 pixels, and there are more for a color": single([[1, 1], [3, 1], [1, 4]]),
        "a single pixel": single(Array(3).fill([1, 1]), { w: 1, h: 1 }),
        "4 × 2 pixels, and samples for 4 of them": single([[4, 1], [1, 1], [1, 1]], { w: 4, h: 2 }),
        "another major version of JFIF": behind(baseline, 0xd8, put(9, 2)(jfif)),
        "an unknown transform in Adobe's segment": behind(baseline, 0xd8, adobe(9)),
        "an Adobe segment behind the first scan": behind(inks, 0xda, adobe(0)),
        "an Adobe segment behind the last scan": behind(inks, 0xda, adobe(0), 3),
        "a segment with a similar name": behind(inks, 0xd8, segment(0xee, "AdobeX", Buffer.alloc(6))),
        "arithmetic coding in a file without it": behind(baseline, 0xc0, segment(0xcc, 0, 16)),
        "codes for a lossless file that no scan needs": behind(extended, 0xd8, segment(0xc4, 3, 1, Buffer.alloc(15), 16)),
        "all scans behind the first one are missing": fixedFile(color, 2, progression.slice(0, 1)),
    };
}

async function testOdd() {
    const odd = oddFiles(), names = Object.keys(odd), files = Object.values(odd), text = await checkValid("unusual files", files, { nameOf: i => names[i] });
    // All markers may have some fill bytes in front of them (T.81, B.1.1.2). libjpeg refuses those of the first one.
    const plain = files.slice(0, 3), filled = plain.map((file, i) => bytes(Buffer.alloc(i + 1, 255), file));
    check(isDeepStrictEqual(await Promise.all([defined(filled), ours(filled)]), await Promise.all([defined(plain), ours(plain)])), "bytes FF in front of a file change nothing");
    return text;
}

// All combinations of identifiers, JFIF segments and Adobe segments
async function testSpaces() {
    const names = [["\x01"], ["R"], ["\x01\x02\x03"], ["\0\x01\x02"], ["RGB"], ["rgb"], ["BGR"], ["\x01\x02\x03\x04"], ["CMYK"]].map(([text]) => [...Buffer.from(text, "latin1")]);
    const starts = [[], jfif, segment(0xe0, jfif.subarray(4, -1)), segment(0xe0, "JFXX\0", Buffer.alloc(9)), segment(0xe0, "JFIF", Buffer.alloc(10))];
    const others = [[], adobe(0), adobe(1), adobe(2), adobe(2, 11), adobe(1, 30), bytes(adobe(0), adobe(1)), bytes(adobe(1), adobe(0)), segment(0xee, "adobe", Buffer.alloc(9))];
    const files = names.flatMap(list => {
        const picture = fixedPicture(list.map(() => [1, 1]), { names: list, w: 8, h: 8 }), file = fixedFile(picture, 0, [[[...list.keys()], 0, 63, 0, 0]]);
        return [...starts.flatMap((a, i) => others.map((b, j) => behind(file, 0xd8, bytes(...(i + j) % 2 ? [a, b] : [b, a].map(part => Buffer.from(part)))))),
            // JFIF only counts in front of the first scan, and Adobe's segment in front of any scan.
            behind(fixedFile(picture, 0, apart(list.length)), 0xda, bytes(adobe(1), jfif))];
    });
    // ffmpeg can't find the end of an Adobe segment that is too short, and takes the names CMYK for such a segment.
    return checkValid("files with JFIF and Adobe segments", files, { ask: () => false });
}

// H.1.2.3: the first decision is zero for all 1024 × 512 samples of
// each scan. Table D.3 and D.1.8 give the same two bytes four times.
async function testLosslessArithmetic() {
    const ids = [67, 77, 89, 75];
    const frame = segment(0xcb, 16, 2, 0, 4, 0, 4, ids.flatMap(id => [id, 0x11, 0]));
    const scans = ids.map(id => bytes(segment(0xda, 1, id, 0, 1, 0, 0), 0x4b, 0xc6));
    const file = bytes(255, 216, frame, scans, 255, 217), [result] = await ours([file]);
    // Each ink has level 128. The color and black each leave 127/255 of the light.
    check(result.w === 1024 && result.h === 512 && result.pixels.every((x, i) => x === (i % 4 === 3 ? 255 : 63)),
        "lossless arithmetic CMYK", file);
    return "Four scans of lossless arithmetic CMYK at 16 bits.";
}

async function testMetadata() {
    const plain = Array(3).fill([1, 1]), file = fixedFile(fixedPicture(plain), 0, together), scans = fixedFile(fixedPicture(plain), 0, apart(3));
    const [profile, another] = await each(["p3", "srgb"], async name => {
        const png = await sharp({ create: { width: 1, height: 1, channels: 3, background: "red" } }).withIccProfile(name).png().toBuffer();
        return (await sharp(png).metadata()).icc;
    });
    const part = (...options) => icc(profile, ...options), xmp = segment(0xe1, "http://ns.adobe.com/xap/1.0/\0<x:xmpmeta/>");
    // The file, its orientation, and its profile. A result never keeps the other one, which is sRGB, but the first one has to win before that.
    const cases = [
        ...many(20, i => [exif(i >> 1, { big: i % 2 }), i >> 1 >= 1 && i >> 1 <= 8 ? i >> 1 : 1]),
        [bytes(xmp, exif(6)), 6],
        [bytes(exif(6), exif(3)), 6],
        [exif(6, { name: "Exif\0\x01" }), 1],
        [exif(6, { kind: 4 }), 1],
        [exif(6, { tag: 275 }), 1],
        [part([1], 1), 1, profile],
        [part([1, 2, 3], 3), 1, profile],
        [bytes(part([2], 3), exif(8), part([3, 1], 3)), 8, profile],
        [bytes(part([1], 2), part([2], 2), icc(Buffer.alloc(0), [1], 1)), 1],
        [part([1, 3], 3), 1],
        [part([1, 2, 2], 3), 1],
        [part([0, 1, 2], 3), 1],
        [part([1], 1, "ICC_PROFILE\x01"), 1],
        [icc(Buffer.alloc(0), [1], 1), 1],
    ].map(([more, ...want]) => [behind(file, 0xd8, more), ...want]);
    cases.push([behind(file, 0xda, bytes(exif(6), part([1], 1))), 1],
        // Between two scans, only a profile with a single part counts.
        [behind(scans, 0xda, bytes(exif(6), part([1], 1))), 1, profile],
        [behind(scans, 0xda, part([1, 2], 2)), 1],
        [behind(behind(scans, 0xd8, part([1], 2)), 0xda, part([2], 2)), 1],
        [behind(scans, 0xda, part([1], 1), 2), 1],
        // Those behind the last scan change nothing, and between scans there can only be one.
        [behind(behind(scans, 0xda, part([1], 1)), 0xda, icc(another, [1], 1), 2), 1, profile],
        [behind(behind(scans, 0xda, part([1], 1), 1), 0xda, icc(another, [1], 1), 2), 1, profile],
        [behind(behind(scans, 0xd8, part([1], 1)), 0xda, icc(another, [1], 1), 2), 1, profile],
        [behind(behind(scans, 0xda, part([1], 1)), 0xda, icc(another, [1], 1), 1), 1]);
    const files = cases.map(([file]) => file), movies = await defined(files), profileOf = async file => (await sharp(Buffer.from((await convert(file, { format: "webp", quality: 100 })).data)).metadata()).icc;
    const kept = await each(files, profileOf);
    cases.forEach(([, orientation, want], i) => {
        const { profile: found, orientation: turn } = movies[i];
        check(turn === orientation && isDeepStrictEqual(found && Buffer.from(found), want ?? null), `metadata ${i}: the definition says ${turn} and ${found?.length} bytes`, files[i]);
        check(want ? saysSame(kept[i], want) : !kept[i], `metadata ${i}: our result has a profile with ${kept[i]?.length} bytes`, files[i]);
    });
    // Our own results keep a profile, also if it needs more than one segment. No shorter one says the same as this, with a tag that nobody knows.
    const long = profileWith({ space: "p3", more: ["zzzz"] });
    for (const length of [long.length, 200000]) {
        const want = Buffer.alloc(length);
        long.copy(want);
        want.writeUInt32BE(length);
        const source = pngFile({ w: 8, h: 8, frames: [{ x: 0, y: 0, w: 8, h: 8, pixels: Buffer.alloc(256, 255) }], profile: want });
        const [movie] = await defined([Buffer.from((await convert(source, { format: "jpeg" })).data)]);
        check(want.equals(Buffer.from(movie.profile ?? [])), `a JPEG file keeps a profile with ${length} bytes`);
    }
    return checkValid("files with orientations and profiles", files, { movies });
}

// A block of n × n samples uses the first n waves in each direction, with the weights of the 8 × 8 transform.
function reducedSample({ levels, steps, squares }, x, y, n, bits) {
    const block = levels[Math.floor(y / n) * squares[0] + Math.floor(x / n)];
    const wave = (at, k) => Math.cos((2 * (at % n) + 1) * k * Math.PI / (2 * n)) * (k ? 1 : Math.SQRT1_2) / 2;
    let sample = 2 ** (bits - 1);
    for (let v = 0; v < n; v++) for (let u = 0; u < n; u++)
        sample += block[8 * v + u] * steps[8 * v + u] * wave(x, u) * wave(y, v);
    return clamp(sample * 255 / (2 ** bits - 1));
}

// A component with fewer samples can use more frequencies before it needs interpolation.
function reducedPlanes(photo, w, h, n, bits) {
    const [across, down] = largest(photo);
    const components = photo.components.map(c => {
        let scale = 1;
        while (n * scale < 8 && across % (2 * scale * c.across) === 0 && down % (2 * scale * c.down) === 0) scale *= 2;
        const width = Math.ceil(w * c.across * scale / across), height = Math.ceil(h * c.down * scale / down);
        const samples = many(width * height, i => reducedSample(c, i % width, Math.floor(i / width), n * scale, bits));
        return { across: scale * c.across, down: scale * c.down, plane: { w: width, h: height, samples } };
    });
    return components.map((c, i) => enlarge({ w, h, components }, i, c.plane, across <= 2 * c.across && down <= 2 * c.down));
}

// The same levels in a sequential file and a progressive stream. Use whole blocks so that no other resize is needed.
async function testReductions() {
    let farthest = 0, pairs = 0;
    const layouts = [1, 3, 4].map(count => Array(count).fill([1, 1]));
    layouts.push([[2, 2], [1, 1], [1, 1]], [[1, 2], [3, 1], [1, 1]], [[1, 1], [4, 4], [2, 2]]);
    // A.1.1 also allows factors which do not divide the largest one.
    layouts.push([[3, 1], [2, 1], [1, 1]], [[1, 2], [1, 1], [1, 3]], [[4, 4], [3, 3], [2, 2]], [[3, 2], [2, 3], [1, 1]]);
    for (const bits of [8, 12]) for (const factors of layouts) for (let orientation = 1; orientation <= 8; orientation++) {
        const count = factors.length, separate = factors.reduce((sum, [x, y]) => sum + x * y, 0) > 10;
        const kind = count === 1 ? "gray" : count === 3 ? "rgb" : "cmyk", inverted = count === 4 && often(50);
        const picture = fixedPicture(factors, { bits, names: count === 4 ? [67, 77, 89, 75] : [82, 71, 66] });
        const scans = progressiveScans(picture.picture, { most: 3 }).scans.map(({ parts, first, last, high, low }) => [parts, first, last, high, low]);
        const header = bytes(exif(orientation, { big: often(50) }), inverted ? adobe(0) : []);
        const make = (process, scans) => behind(fixedFile(picture, process, scans, between(1, 5)), 0xd8, header);
        const plain = make(bits === 8 ? 0 : 1, separate ? apart(count) : [[[...picture.picture.parts.keys()], 0, 63, 0, 0]]), progressive = make(2, scans);
        const photo = libjpeg.levels(plain);
        check(isDeepStrictEqual(photo.components, libjpeg.levels(progressive).components), "the levels differ before reduction", progressive);
        for (const n of [8, 4, 2, 1]) {
            const w = photo.w * n / 8, h = photo.h * n / 8, width = orientation > 4 ? h : w, height = orientation > 4 ? w : h;
            const planes = reducedPlanes(photo, w, h, n, bits);
            const want = turned(many(w * h, i => colorOf({ kind, inverted }, planes.map(p => p[i]))), w, h, orientation);
            const [whole] = await ours([plain], { width, height });
            const stream = new ReadableStream({ start(to) {
                for (let i = 0; i < progressive.length; i += 101) to.enqueue(progressive.subarray(i, i + 101));
                to.close();
            } });
            const [read] = readPng(Buffer.from((await convert(stream, { format: "png", width, height })).data));
            check(isDeepStrictEqual(whole, read), `the scans change a reduction to ${n}/8`, progressive);
            const far = want.reduce((most, rgb, i) => Math.max(most, ...rgb.map((v, j) => Math.abs(v - read.pixels[4 * i + j]))), 0);
            const limit = count === 4 ? 2 : factors.some(([x, y]) => x > 1 || y > 1) ? 1.5 : 1;
            check(read.w === width && read.h === height && far < limit, `${kind}, ${bits} bits, ${n}/8: ${far} away`, plain);
            farthest = Math.max(farthest, far);
            pairs++;
        }
    }
    return `${pairs} pairs at full size, 1/2, 1/4 and 1/8. The farthest colors: ${farthest.toFixed(2)}`;
}

/* ---- Files of encoders ---- */

// libjpeg with all of its settings
function byLibjpeg({ w, h, rgb }) {
    const space = one(["gray", "rgb", "ycc", "ycc", "ycc", "cmyk", "ycck"]), count = { gray: 1, cmyk: 4, ycck: 4 }[space] ?? 3, bits = often(30) ? 12 : 8;
    const samples = many(w * h * count, i => count === 4 && i % 4 === 3 ? 255 - rgb[3 * (i >> 2)] : rgb[count === 1 ? 3 * i : 3 * Math.floor(i / count) + i % count]);
    const factors = many(count, () => [1, 1]);
    if (space === "ycc" || space === "ycck") {
        // An MCU has at most 10 squares.
        const across = between(1, 4), down = between(1, Math.min(4, Math.floor((space === "ycc" ? 8 : 4) / across)));
        for (const i of space === "ycc" ? [0] : [0, 3]) factors[i] = [across, down];
    }
    const picture = { bits, parts: factors.map(([across, down]) => ({ across, down })) };
    // Without scans of its own, a file has one with everything. It takes at most 100 scans.
    const scans = one([() => [], () => sequentialScans(picture), () => progressiveScans(picture, { most: 3 }).scans, () => progressiveScans(picture, { most: 3 }).scans])();
    return libjpeg.encoded({ w, h, count, samples: bits === 12 ? samples.map(v => Math.round(v * 4095 / 255)) : samples },
        { bits, space, quality: between(1, 100), factors, restart: often(30) ? between(1, 9) : 0, optimize: often(30), scans });
}

const bySharp = ({ w, h, rgb }) => sharp(rgb, { raw: { width: w, height: h, channels: 3 } }).toColourspace(one(["srgb", "srgb", "srgb", "b-w", "cmyk"])).jpeg({
    quality: between(1, 100), progressive: often(50), chromaSubsampling: one(["4:2:0", "4:4:4"]), optimiseScans: often(50), optimiseCoding: often(50),
    trellisQuantisation: often(50), overshootDeringing: often(50), quantisationTable: some(9) }).toBuffer();

const byFfmpeg = picture => encoded(picture, "mjpeg", one(["yuvj420p", "yuvj422p", "yuvj444p"]), "image2pipe", ["-q:v", String(between(1, 31)), "-huffman", one(["default", "optimal"])]);

async function testEncoders(count) {
    const pictures = () => many(count, () => drawing(...size(48))), lines = [];
    lines.push(await checkValid("files of libjpeg", pictures().map(byLibjpeg)));
    lines.push(await checkValid("files of sharp", await Promise.all(pictures().map(bySharp))));
    lines.push(await checkValid("files of ffmpeg", await each(pictures(), byFfmpeg)));
    // Our own results come from pictures without losses, and from photos, whose squares can stay as they are.
    // Those with few pixels have a single scan, see oneScan() in Spec/Files.lean. So some pictures are larger.
    const scansOf = ({ format, quality, w, h }) => format === "baseline-jpeg" || w * h <= (quality <= 80 ? 128 * 128 : 100 * 100) ? "baseline" : "progressive";
    const large = () => many(Math.ceil(count / 8), () => drawing(between(129, 150), between(129, 150)));
    for (const [kind, make] of [["PNG files", image => image.png()], ["JPEG files", image => image.jpeg({ quality: 95 })]]) {
        const sources = await Promise.all([...pictures(), ...large()].map(async ({ w, h, rgb }) => ({ w, h, source: await make(sharp(rgb, { raw: { width: w, height: h, channels: 3 } })).toBuffer() })));
        const jobs = sources.flatMap((source, i) => ["jpeg", "baseline-jpeg"].map(format => ({ ...source, format, quality: [1, 30, 75, 90, 98, 100][i % 6] })));
        const files = await each(jobs, async ({ source, format, quality }) => Buffer.from((await convert(source, { format, quality })).data)), movies = await defined(files);
        movies.forEach((movie, i) => check(photoOf(movie)?.[scansOf(jobs[i])], `our result is ${scansOf(jobs[i])}`, files[i]));
        lines.push(await checkValid(`own results from ${kind}`, files, { movies }));
    }
    const white = await sharp({ create: { width: 1200, height: 800, channels: 3, background: "white" } }).png().toBuffer();
    lines.push(await checkValid("large white pictures", await each(["jpeg", "baseline-jpeg"], async format => Buffer.from((await convert(white, { format, quality: 80 })).data))));
    return lines.join("\n");
}

/* ---- Damaged files ---- */

// Files that break a rule each
function brokenFiles() {
    const color = fixedPicture([[2, 2], [1, 1], [1, 1]]), { steps } = color;
    const baseline = fixedFile(color, 0, together), extended = fixedFile(color, 1, apart(3)), progressive = fixedFile(color, 2, progression), restarts = fixedFile(color, 0, together, 1);
    const all = [0, 63, 0, 0], dc = [0, 0, 0, 0], ac = [1, 63, 0, 0], zero = [0, 0, ""], end = [1, 0, ""], ones = n => "1" + "0".repeat(n - 1);
    const small = byHand(0, [[all, [zero, end]]]), header = split(baseline).find(part => part[1] === 0xc0).subarray(4);
    const scan = (n, at, ...values) => replaced(progressive, 0xda, put(at, ...values), n);
    const without = (file, marker, n) => replaced(file, marker, () => [], n);
    const codes = (kind, counts, values) => replaced(small, 0xc4, () => segment(0xc4, kind, counts, Buffer.alloc(16 - counts.length), values));
    const frame = (at, ...values) => replaced(baseline, 0xc0, put(at, ...values));
    const picture = (factors, scans = together, options = {}) => fixedFile(fixedPicture(factors, options), 0, scans);
    const swapped = (file, from, to) => {
        const at = file.indexOf(from);
        return bytes(file.subarray(0, at), to, file.subarray(at + from.length));
    };
    return {
        // Markers and segments
        "each segment begins with a marker": [behind(baseline, 0xc0, [0])],
        "a marker isn't FF 00": [behind(baseline, 0xc0, [255, 0]), behind(small, 0xda, [255, 255, 0])],
        "restart markers count from 0 to 7, and again from 0": [swapped(restarts, Buffer.from([255, 0xd1]), [255, 0xd2])],
        "TEM, SOI and restart markers aren't between segments": [1, 0xd0, 0xd7, 0xd8].map(marker => behind(baseline, 0xc0, [255, marker])),
        "the length of a segment includes its own two bytes": [behind(baseline, 0xc0, [255, 0xfe, 0, 1])],
        "nothing is missing at the end": [...[3, 5, 100, 200, 500, -2, -1].map(n => baseline.subarray(0, n)), byHand(0, [[all, [zero]]]),
            behind(baseline, 0xc0, segment(0xdb, many(40, i => i + 1))), codes(3, [0, 2], [1]), without(restarts, 0xdd)],
        "a file has one frame, then its scans, and no unknown segments": [replaced(baseline, 0xc0, part => bytes(part, part)),
            swapped(without(small, 0xda), Buffer.from([255, 0xc0]), bytes(split(small).at(-2), [255, 0xc0])),
            ...[0x02, 0xbf, 0xc8, 0xf0, 0xfd].map(marker => behind(baseline, 0xc0, segment(marker, "text")))],
        "a file has a frame": [Buffer.from([255, 0xd8, 255, 0xd9])],
        // Tables
        "steps have one or two bytes": [replaced(baseline, 0xdb, put(4, 0x20))],
        "tables of steps have the numbers 0 to 3": [behind(baseline, 0xdb, stepsSegment(4, Array(64).fill(1))), frame(12, 4)],
        "no step is 0": [replaced(baseline, 0xdb, put(9, 0))],
        "codes are for first or for other levels, and have the numbers 0 to 3": [codes(0x20, [1], [0]), codes(0x14, [1], [0])],
        "a table has at most 256 codes": [codes(0, [0, 0, 0, 0, 0, 0, 0, 0, 255, 2], Array(257).fill(0))],
        "no code only has ones": [codes(0, [2], [0, 1]), codes(0, [0, 4], [0, 1, 2, 3])],
        "codes for first levels say how many bits there are": [codes(0, [1], [16]), codes(0, [1, 1], [0, 16])],
        "the length of a restart interval has two bytes": [[0, 1, 0], [1]].map(data => replaced(restarts, 0xdd, () => segment(0xdd, data))),
        // The frame
        "samples have 8 bits, or 12 in files that aren't baseline": [frame(4, 12), replaced(extended, 0xc1, put(4, 9))],
        "a picture has a width": [frame(7, 0, 0)],
        "a height that only comes behind the first scan": [[[0, 0], 24], [[0, 24], 23], [[0, 32], 24], [[255, 255], 24]].map(([before, lines]) =>
            behind(replaced(extended, 0xc1, put(5, ...before)), 0xda, segment(0xdc, 0, lines))),
        "a picture has a height": [frame(5, 0, 0)],
        "a picture has components": [frame(9, 0)],
        "a picture has at least one bit for 32 × 32 pixels": [byHand(0, [[all, [zero, end]]], { w: 2056 })],
        "two components": [picture([[1, 1], [1, 1]], [[[0, 1], 0, 63, 0, 0]])],
        "more than four components": [picture(Array(5).fill([1, 1]), [[[0, 1, 2, 3], 0, 63, 0, 0], [[4], 0, 63, 0, 0]])],
        "a frame header has the length for its components": [bytes(header, 0), header.subarray(0, -3)].map(data => replaced(baseline, 0xc0, () => segment(0xc0, data))),
        "each component has its own identifier": [picture(Array(3).fill([1, 1]), together, { names: [1, 2, 2] })],
        "sampling factors go from 1 to 4": [frame(11, 0x02), frame(11, 0x51)],
        "sampling factors that aren't divisors of the largest one": [picture([[3, 1], [2, 1], [1, 1]]), picture([[1, 2], [1, 1], [1, 3]])],
        "lossless JPEG": [frame(1, 0xc3)],
        "arithmetic coding": [replaced(extended, 0xc1, put(1, 0xc9))],
        "hierarchical JPEG": [frame(1, 0xc5), behind(baseline, 0xdb, segment(0xde, header))],
        // The headers of scans
        "a scan has one to four components": [0, 5].map(n => replaced(baseline, 0xda, put(4, n))),
        "a scan header has the length for its components": [replaced(baseline, 0xda, put(4, 2))],
        "the components of a scan have the order of the frame": [put(5, 9), put(5, 2, 0x11, 1, 0), put(7, 1)].map(change => replaced(baseline, 0xda, change)),
        "codes have the numbers 0 to 3, or 0 and 1 in baseline files": [replaced(codes(2, [1], [0]), 0xda, put(6, 0x20)), replaced(extended, 0xda, put(6, 4))],
        "an MCU of several components has at most 10 squares": [picture([[3, 3], [1, 1], [1, 1]])],
        "a sequential scan has all bits of all levels": [put(11, 1), put(12, 5), put(13, 1)].map(change => replaced(baseline, 0xda, change)),
        "a progressive scan has the first level, or some others of a single component": [scan(0, 12, 1), scan(0, 11, 1, 5), scan(1, 7, 6, 5), scan(1, 8, 64)],
        "a scan leaves out at most 13 bits": [scan(1, 9, 0x0e)],
        "a later scan adds one bit": [scan(5, 9, 0x20), scan(5, 9, 0x12)],
        "the first level comes before the others (G.1.1.1.1)": [without(progressive, 0xda)],
        "each level has a first scan, and then one for each missing bit (G.1.1.1.2)": [without(progressive, 0xda, 1), scan(5, 9, 0x10),
            replaced(progressive, 0xda, part => bytes(part, part), 1), replaced(extended, 0xda, part => bytes(part, part))],
        "the steps of a component come before its scans": [without(baseline, 0xdb, 1)],
        "a component has the same steps in all of its scans (B.2.2)": [behind(progressive, 0xda, stepsSegment(0, Array(64).fill(40)))],
        "baseline files have steps up to 255 (Table B.4)": [replaced(baseline, 0xdb, () => stepsSegment(0, Array(64).fill(256), true))],
        "the codes of a scan come before it": [without(progressive, 0xc4), replaced(extended, 0xda, put(6, 0x33))],
        "the number of lines is right behind the first scan": [replaced(extended, 0xda, part => bytes(segment(0xdc, 0, 24), part)), behind(extended, 0xda, segment(0xdc, 0, 24), 1)],
        "the number of lines has two bytes": [[24], [0, 24, 0]].map(data => behind(extended, 0xda, segment(0xdc, data))),
        "the number of lines isn't 0": [behind(extended, 0xda, segment(0xdc, 0, 0))],
        "each component has a scan": [without(extended, 0xda, 1)],
        "in the end, first levels lack at most 10 bits, or 14 if samples have 12": [byHand(2, [[[0, 0, 0, 11], [[0, 1, "0"]]]])],
        // The data of scans
        "each code is in its table": [byHand(0, [[all, [zero, [null, 0, "1".repeat(16)]]]])],
        "the first level has at most 11 bits, or 15 if samples have 12": [byHand(0, [[all, [[0, 11, ones(11)], end]]]),
            byHand(0, [[all, [[0, 10, "0".repeat(10)], end, [0, 1, "0"], end, [0, 1, "0"], end]]], { w: 24 }),
            byHand(1, [[all, [[0, 15, ones(15)], end]]], { bits: 12 }), byHand(2, [[[0, 0, 0, 1], [[0, 10, "1".repeat(10)]]]])],
        "only progressive files have a common end of several squares": [byHand(0, [[all, [zero, [1, 0x10, "0"]]]])],
        "16 zeros aren't the end of a square": [byHand(0, [[all, [zero, ...Array(4).fill([1, 0xf0, ""])]]]), byHand(2, [[dc, [zero]], [[1, 16, 0, 0], [[1, 0xf0, ""]]]]),
            byHand(2, [[dc, [zero]], [[1, 16, 0, 1], [end]], [[1, 16, 1, 0], [[1, 0xf0, ""]]]])],
        "other levels have at most 10 bits, or 14 if samples have 12": [byHand(0, [[all, [zero, [1, 11, ones(11)], end]]]),
            byHand(1, [[all, [zero, [1, 15, ones(15)], end]]], { bits: 12 }), byHand(2, [[dc, [zero]], [[1, 63, 0, 1], [[1, 10, ones(10)], end]]])],
        "no square has more levels than its scan": [byHand(0, [[all, [zero, ...Array(4).fill([1, 0xf1, "1"])]]]), byHand(2, [[dc, [zero]], [[1, 5, 0, 0], [[1, 0x51, "1"]]]]),
            byHand(2, [[dc, [zero]], [[1, 5, 0, 1], [end]], [[1, 5, 1, 0], [[1, 0x51, "1"]]]])],
        "a later scan has a single bit of each level": [byHand(2, [[dc, [zero]], [[1, 5, 0, 1], [end]], [[1, 5, 1, 0], [[1, 0x02, "10"], end]]])],
        "a common end of squares is inside of a restart interval": [byHand(2, [[dc, [zero]], [ac, [[1, 0x10, "0"]]]])],
        "there is nothing behind the last square of a restart interval": [behind(small, 0xda, [0]), behind(baseline, 0xda, Buffer.alloc(99)),
            behind(baseline, 0xc0, segment(0xdd, 0, 1)), swapped(restarts, Buffer.from([255, 0xd1]), [0, 0, 255, 0xd1])],
        "a scan has all restart intervals": [replaced(restarts, 0xda, part => part.subarray(0, part.lastIndexOf(Buffer.from([255, 0xd4]))))],
        "a restart marker is between two restart intervals": [behind(small, 0xda, [255, 0xd0]), behind(restarts, 0xda, [255, 0xd5])],
    };
}

// T.81 has these rules, but libjpeg reads files that break them without a warning, at least some of them.
const unnoticed = [
    "a marker isn't FF 00", "TEM, SOI and restart markers aren't between segments", "the length of a segment includes its own two bytes",
    "no step is 0", "samples have 8 bits, or 12 in files that aren't baseline", "a height that only comes behind the first scan",
    "two components", "sampling factors that aren't divisors of the largest one", "each component has its own identifier",
    "codes have the numbers 0 to 3, or 0 and 1 in baseline files",
    "each level has a first scan, and then one for each missing bit (G.1.1.1.2)", "a component has the same steps in all of its scans (B.2.2)",
    "baseline files have steps up to 255 (Table B.4)", "the number of lines is right behind the first scan",
    "the number of lines has two bytes", "the number of lines isn't 0", "each component has a scan",
    "in the end, first levels lack at most 10 bits, or 14 if samples have 12",
    "the first level has at most 11 bits, or 15 if samples have 12", "only progressive files have a common end of several squares",
    "16 zeros aren't the end of a square", "other levels have at most 10 bits, or 14 if samples have 12",
    "no square has more levels than its scan", "a common end of squares is inside of a restart interval",
    "there is nothing behind the last square of a restart interval", "a restart marker is between two restart intervals",
];

async function testBroken() {
    const broken = Object.entries(brokenFiles()).flatMap(([rule, files]) => files.map(file => ({ rule, file }))), files = broken.map(({ file }) => file);
    const [movies, own] = await Promise.all([defined(files), ours(files)]), missed = new Set();
    broken.forEach(({ rule, file }, i) => {
        check(reason(movies[i]) === rule, `a file breaks only one rule, "${rule}": ${reason(movies[i])}`, file);
        const theirs = libjpeg.levels(file);
        if (!theirs.error && !theirs.warnings.length) missed.add(rule);
        check(!movies[i].unsupported || reasons.includes(own[i].error), `our package says ${own[i].error} for an unsupported kind of file: ${rule}`, file);
    });
    for (const rule of new Set([...missed, ...unnoticed])) check(missed.has(rule) === unnoticed.includes(rule), `libjpeg ${missed.has(rule) ? "reads a file" : "notices"} that breaks a rule: ${rule}`);
    // The largest size needs gigabytes, if a program makes room for all squares. So only the definition gets it.
    const color = fixedPicture(Array(3).fill([1, 1])), huge = [[0, together], [2, progression]].map(([process, scans]) => replaced(fixedFile(color, process, scans), 0xc0 + process, put(5, 255, 255, 255, 255)));
    for (const movie of await defined(huge)) check(reason(movie) === "a picture has at least one bit for 32 × 32 pixels", `a huge picture: ${reason(movie)}`);
    const spec = new URL("../../proofs/Spec/", import.meta.url), text = readdirSync(spec).filter(name => /^Jpeg.*\.lean$/.test(name)).map(name => readFileSync(new URL(name, spec), "utf8")).join("");
    // Files without SOI don't come to readJpeg, and only results have to keep the other rules.
    const strict = ["a file begins with SOI", "the last byte is filled up with ones", "the names of the components are 1, 2 and 3 (T.871, 10)", "a finished picture has all bits of all levels"];
    const rules = new Set([...text.matchAll(/\b(?:rule|supported|damaged|undefined) "([^"]+)"/g)].map(match => match[1]).filter(rule => !strict.includes(rule)));
    for (const rule of rules) check(broken.some(file => file.rule === rule), `there is a file that breaks the rule "${rule}"`);
    return `${files.length} files break one of ${rules.size} rules each. libjpeg reads some files that break ${missed.size} of them.`;
}

// Some bytes change at random. libjpeg has to find a fault if there is one.
async function testChanges(count) {
    const made = await Promise.all(many(count, i => i % 2 ? i % 4 === 1 ? bySharp(drawing(...size(32))) : byLibjpeg(drawing(...size(32))) : randomFile(...size(24), i % 4 === 0).file)), all = made.map(changed);
    const found = await defined(all);
    // Some sizes are far too large for so few bytes. libjpeg would still make room for all levels.
    const side = file => Math.max(0, ...[...(/\xff[\xc0-\xc2]...(..)(..)/s.exec(file.toString("latin1")) ?? []).slice(1)].map(text => Buffer.from(text, "latin1").readUInt16BE()));
    const kept = [...all.keys()].filter(i => found[i].steps || side(all[i]) < 100), files = kept.map(i => all[i]), movies = kept.map(i => found[i]);
    let missed = 0;
    movies.forEach((movie, i) => {
        if (movie.steps) return;
        const theirs = libjpeg.levels(files[i]);
        if (theirs.error || theirs.warnings.length) return;
        missed++;
        check(unnoticed.includes(reason(movie)), `libjpeg reads a file that breaks a rule: ${reason(movie)}`, files[i]);
    });
    const unsupported = files.filter((_, i) => movies[i].unsupported);
    (await ours(unsupported)).forEach(({ error }, i) => check(reasons.includes(error), `our package says ${error} for an unsupported kind of file`, unsupported[i]));
    const valid = [...files.keys()].filter(i => movies[i].steps);
    // ffmpeg only finds a restart marker if the unused bits in front of it are all the same.
    const text = await checkValid("changed files that are still valid", valid.map(i => files[i]), { movies: valid.map(i => movies[i]), ask: file => !file.includes(Buffer.from([255, 0xd0])) });
    return `${files.length} files have random changes. libjpeg overlooks the faults of ${missed}.\n${text}`;
}

const start = performance.now();
for (const test of [() => testRandom(200, false), () => testRandom(200, true), () => testEncoders(48), testSpaces, testMetadata, testOdd, testBroken, () => testChanges(600), testReductions, testLosslessArithmetic]) {
    console.log(await test());
    if (process.env.TIMES) console.log(`  ${((performance.now() - start) / 1000).toFixed(1)} s`);
}
finish();
