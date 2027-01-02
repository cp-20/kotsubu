// What has to be true for each picture, file and choice of options. A property has make(random), which gives an example, and holds(example, engine), which throws if it isn't
// true for it. An example is { w, h, frames, plays, source, options }: a movie, or a picture with a single frame, how its file is made, and what is asked for.
// An example says everything, so that shrink.mjs can make it smaller, and a test can repeat it.
import sharp from "sharp";
import { ownChance } from "../../native/test/readers/sources.mjs";
import { apart, bytes, fixedFile, fixedPicture, icc, progression, random as jpegChance, randomFile, segment, split, together } from "../../native/test/readers/writers/jpeg.mjs";
import { filled, frame, random as vp8Chance, randomFrame, webp, write } from "../../native/test/readers/writers/vp8.mjs";
import { fileOf, hasProfile, tiffFile, lit, orientationOf, plainOf, profileOf, sourceFor } from "./files.mjs";
import { arithmeticFile, change, losses } from "./jpegs.mjs";
import { largeFile, squares } from "./large.mjs";
import { all as profiles, profileIn, same as srgb, saysSame, withoutProfile, withProfile } from "./profiles.mjs";
import { placeIn, picture, seen, sizeFor, turned } from "./pictures.mjs";
import { exifOf, pngFile, readPng, screensOf } from "./png.mjs";
import { apartBy, drawing, drawnByOthers, othersDiffer, svgOf } from "./svgs.mjs";
import { clearsToColor, dressed, filmed, filmerFor, keepsAll, lightWrong, looks, recorded, shot, sidesFor, writerFor, writtenBy } from "./shots.mjs";
import { shadowPicture, softPicture } from "./soft.mjs";
import { tiffKinds, tiffOf } from "./tiffs.mjs";
import { canvas, grounds, scenes } from "./turns.mjs";
import { padded } from "../screens.mjs";
import { relations } from "./relations.mjs";
import { insist, readWebp } from "./webp.mjs";
import { compare, compareScreen } from "../../native/test/readers/loss.mjs";

const hex = p => (p >>> 0).toString(16).padStart(8, "0");
function same(found, wanted, w, what) {
    insist(found.length === wanted.length, `${what}: ${found.length} pixels instead of ${wanted.length}`);
    const at = found.findIndex((p, i) => p !== wanted[i]);
    insist(at < 0, `${what}: the pixel (${at % w}, ${Math.floor(at / w)}) is ${hex(found[at])} instead of ${hex(wanted[at])}`);
}
const equal = (a, b) => a.length === b.length && Buffer.from(a.buffer, a.byteOffset, a.length).equals(Buffer.from(b.buffer, b.byteOffset, b.length));
const still = (random, { w, h, pixels }) => ({ w, h, frames: [{ x: 0, y: 0, w, h, pixels }], source: sourceFor(random) });
const read = (data, format) => format === "png" ? readPng(data) : readWebp(data);
const plain = { kind: "png" };
/** Whether a result with these options never has losses. The usual quality is 90. */
const isExact = ({ format = "webp", quality = 90 }) => format === "png" || format === "webp" && quality === 100;

/** Frames that change a little, or a lot, or go back to what was there before */
function movie(random, most = 1500, count = random.between(2, 6)) {
    const { some, one, often, between } = random, simple = often(60), [w, h] = sizeFor(random, most), opaque = often(40), calm = often(30);
    const own = (size, more = {}) => picture(random, { size, simple, opaque, ...more }), frames = [];
    for (let k = 0; k < count; k++) {
        const last = frames.findLast(f => f.w === w && f.h === h), kind = k ? some(10) : 0, time = 10 * (often(10) ? some(2) : between(2, 60)), rest = { time, gone: one([0, 0, 0, 1, 2]), blend: simple && often(50) };
        if (calm && last && often(60)) frames.push({ ...last, ...rest });
        else if (kind < 2 || !last) frames.push({ x: 0, y: 0, ...own([w, h]), ...rest });
        else if (kind < 7) {
            // The same picture again, but for a few pixels or an area
            const pixels = (kind === 6 ? frames.find(f => f.w === w && f.h === h) : last).pixels.slice();
            for (let n = some(4); n; n--) { const at = placeIn(random, w, h); pixels[at] = simple && !opaque && often(25) ? 0 : (some(2 ** 24) | 0xff000000) >>> 0; }
            if (often(40)) {
                const x = some(w), y = some(h), across = 1 + some(w - x), down = 1 + some(Math.min(h - y, 20)), part = own([across, down]);
                for (let j = 0; j < down; j++) pixels.set(part.pixels.subarray(j * across, (j + 1) * across), (y + j) * w + x);
            }
            frames.push({ x: 0, y: 0, w, h, pixels, ...rest });
        } else {
            const x = some(w), y = some(h);
            frames.push({ x, y, ...own([1 + some(w - x), 1 + some(h - y)]), ...rest });
        }
    }
    return { w, h, frames, plays: some(4) };
}

/** A block with a strong color jumps over something flat or stripes, and an area gets weak stripes, or two colors of the same brightness in it change places. Frames of such films only store parts, and what they
 *  leave out or forget stays on the screen. Some rows and columns, or small holes, can be transparent. */
function jumping({ some, one, often, between }, twice) {
    const [w, h] = twice ? [2 * between(10, 35), 2 * between(8, 20)] : [between(20, 70), between(16, 40)], strong = [0xffff0000, 0xff0c14f0, 0xff48e80a, 0xff32b4eb, 0xffcc5a19, 0xff808080, some(2 ** 24) + 0xff000000], ground = [one(strong), one(strong)], wide = one([0, 0, 2, 4, 9, 20]);
    const across = often(50), clear = often(twice ? 0 : 25) ? [between(5, 14), between(5, 14)] : [0, 0], holes = often(twice ? 0 : 35) ? Array.from({ length: between(1, 6) }, () => {
        // At an edge of the ground, a hole can borrow either color.
        const [a, b] = [some(w), some(h)], edge = v => wide && often(60) ? Math.max(0, Math.round(v / wide) * wide - between(0, 4)) : v;
        return [across ? edge(a) : a, across ? b : edge(b), between(1, 5), between(1, 5)];
    }) : [], many = often(50), grain = !twice && often(50) ? some(2 ** 30) : 0, weak = one(twice ? ["pair", "stripes", "stripes"] : [undefined, "pair", "stripes"]), size = twice ? one([2, 4, 8]) : one([1, 1, 2, 4]), far = one(twice ? [7, 7, 10] : [3, 5, 7, 10, 14]), from = [some(w), some(h)];
    const frames = Array.from({ length: between(3, 7) }, (_, k) => {
        const side = one([1, 2, 3, 8, 15, 16, 17]), near = holes.length && often(60) ? one(holes) : undefined, x0 = near ? Math.max(0, near[0] + between(-8 - side, 10)) : some(w), y0 = near ? Math.max(0, near[1] + between(-8 - side, 10)) : some(h), color = often(70) ? one(strong) : undefined, on = some(2), pixels = new Uint32Array(w * h);
        for (let y = 0, i = 0; y < h; y++) for (let x = 0; x < w; x++, i++) {
            if (clear[0] && (x % clear[0] === 1 || y % clear[1] < 2) || holes.some(([a, b, across, down]) => x >= a && x < a + across && y >= b && y < b + down)) continue;
            let p = ground[wide && (across ? x : y) / wide & 1];
            if (weak && x >= from[0] && y >= from[1]) {
                const turn = Math.floor((across ? x : y) / size) + k & 1;
                p = weak === "pair" ? turn ? 0xff0000ff : 0xff008200 : on ? 0xff808080 + (turn ? far : -far) * 0x10101 : 0xff808080;
            }
            // With so many colors, a file can have losses at each quality.
            if (many && !y) p = 0xff000000 + (60 + 2 * x) * 0x10101;
            if (color !== undefined && x >= x0 && x < x0 + side && y >= y0 && y < y0 + side) p = color;
            // Small differences between neighbors, always the same at a place: then also small frames can have losses.
            pixels[i] = grain ? (p ^ (Math.imul(i + grain, 2654435761) >>> 29) * 0x20202) >>> 0 : p;
        }
        return { x: 0, y: 0, w, h, pixels, time: 10 * between(2, 9), gone: 0, blend: false };
    });
    return { w, h, frames, plays: some(3) };
}

/** A colorful ground, which makes the first frame of a reduced GIF file smaller with losses, and an area in it that changes by a few levels in each frame. From quality 90 on, the first frames are pixels then, and the
 *  later ones planes. What the first ones leave out because nobody sees it has to count for the others. */
function drifting({ some, one, often, between }) {
    const [w, h] = [between(24, 70), between(20, 50)], count = between(6, 10), across = between(4, w >> 1), down = between(4, h >> 1), x0 = some(w - across), y0 = some(h - down), grain = some(2 ** 30), waves = often(60), tint = one([[1, 1, 1], [1, 1, 1], [1, 0, 0], [0, 0, 1], [1, -1, 0]]), slow = often(80) && one([1, 1, 2, 3]),
        // Where neighbors change in opposite ways, or only some pixels change, the mean of a block stays, so more can be left out.
        turn = one([() => 1, x => x >> 1 & 1 ? -1 : 1, (x, y) => (x >> 1) + (y >> 1) & 1 ? -1 : 1, (x, y) => (x >> 1) % 5 || (y >> 1) % 2 ? 0 : 1]);
    let far = 0;
    const frames = Array.from({ length: count }, (_, k) => {
        if (k) far += slow || one([1, 1, 1, 0, -1]) * between(1, 4);
        const pixels = Uint32Array.from({ length: w * h }, (_, i) => {
            const x = i % w, y = Math.floor(i / w), noise = Math.imul(i + grain, 2654435761) >>> 0, v = 128 + 50 * Math.sin(x / 5) + 40 * Math.sin(y / 4) & 0xfc;
            const color = x >= x0 && x < x0 + across && y >= y0 && y < y0 + down ? tint.map(c => 120 + c * far * turn(x, y)) : waves ? [v, 255 - v, 90 + (noise >>> 30)] : [37, 91, 151].map(c => noise % 150 * c & 255);
            return 0xff000000 + (color[0] << 16) + (color[1] << 8) + color[2];
        });
        return { x: 0, y: 0, w, h, pixels, time: 10 * between(2, 9), gone: 0, blend: false };
    });
    return { w, h, frames, plays: some(3) };
}

/** Noise, flat screens, and columns, rows and dots that repeat after 2 to 8 pixels, on the full screen or a part. A reduction has two filters, one of them for pictures with many equal neighbors, and only patterns that
 *  repeat look very different with the other one. The first frame decides for all. In the other films, all frames have about as many equal neighbors as the first one, so nobody sees whether a later frame decides again. */
function patterned({ some, one, often, between }) {
    const [w, h] = [between(24, 70), between(20, 50)], grain = some(2 ** 30), palette = Array.from({ length: 60 }, () => 0xff000000 + some(2 ** 24)), strong = [0xff000000, 0xffffffff, 0xff808080];
    const noise = (x, y) => palette[(Math.imul(y * w + x + grain, 2654435761) >>> 0) % palette.length], styles = {
        noise: () => noise,
        flat: () => { const color = one(often(70) ? strong : palette); return () => color; },
        pattern() {
            const [a, b] = often(60) ? one([[0xff000000, 0xffffffff], [0xffffffff, 0xff000000]]) : [one(palette), one(palette)], period = between(2, 8), on = often(60) ? 1 : between(1, period - 1), at = some(period), kind = one(["columns", "rows", "dots"]);
            return (x, y) => (kind === "rows" || (x + at) % period < on) && (kind === "columns" || (y + at) % period < on) ? b : a;
        },
    };
    let last;
    const frames = Array.from({ length: between(4, 9) }, (_, k) => {
        const part = k && often(30), [x0, y0] = part ? [some(w), some(h)] : [0, 0], [across, down] = part ? [between(1, w - x0), between(1, h - y0)] : [w, h];
        const color = styles[k ? one(["noise", "flat", "flat", "pattern", "pattern", "pattern"]) : often(75) ? "noise" : one(["flat", "pattern"])](), before = last, same = k && often(20);
        const pixels = Uint32Array.from({ length: w * h }, (_, i) => { const x = i % w, y = Math.floor(i / w); return same || x < x0 || y < y0 || x >= x0 + across || y >= y0 + down ? before[i] : color(x, y); });
        last = pixels;
        return { x: 0, y: 0, w, h, pixels, time: 10 * between(2, 9), gone: 0, blend: false };
    });
    return { w, h, frames, plays: some(3) };
}

/** Can the frames of a GIF file become brightness and colors at once? See choose_way() in gif.c. */
const mayBePlanes = ({ quality = 90, colors = "auto" }, small) => colors !== "fine" && (quality < 90 || small && (quality < 95 || colors === "simple" && quality < 100));

/** Two scenes of turns.mjs in turns, in a small picture and with a few or many frames */
function turning({ some, one, often, between }, most) {
    const [w, h] = [between(17, 90), between(9, 60)], c = canvas(some, one(Object.values(grounds(some))), w, Math.max(1, Math.min(h, Math.floor(most / w)))), all = Object.values(scenes), pair = [one(all), one(all)], turns = [between(1, 5), between(1, 5)], frames = [];
    const table = Array.from({ length: 256 }, (_, i) => (0xff000000 | (i * 37 & 255) | (i * 107 & 255) << 8 | (i * 59 & 255) << 16) >>> 0), tall = c.s.length / w, count = often(30) ? between(9, 20) : between(3, 8);
    for (let k = 0, turn = 0, left = turns[0]; k < count; k++) {
        frames.push({ x: 0, y: 0, w, h: tall, pixels: Uint32Array.from(c.s, i => table[i]), time: 10 * between(2, 9), gone: 0, blend: often(30) });
        if (!left--) turn ^= 1, left = turns[turn];
        pair[turn](c, k);
    }
    return { w, h: tall, frames, plays: some(3) };
}

/** The screens of a result, and its description */
function shown(result, { w, h, frames, plays }, format) {
    const found = read(result.data, format);
    insist(found.w === w && found.h === h && result.width === w && result.height === h, `the result has ${found.w} × ${found.h} pixels, and says ${result.width} × ${result.height}`);
    insist(result.frames === found.frames.length, `the result has ${found.frames.length} frames, and says ${result.frames}`);
    if (frames.length > 1) {
        insist(found.plays === (plays ?? 0), `the result plays ${found.plays} times`);
        found.frames = atEachTime(found.frames, frames);
    }
    insist(found.frames.length === frames.length, `the result has ${found.frames.length} frames instead of ${frames.length}`);
    return found;
}

/** The frame of the result for each frame of the source, and its number as `place`. If nothing changes, one of its frames can stay for several of them. Browsers show frames of up to 10 ms
 *  for longer, so these stay on their own. */
function atEachTime(found, frames) {
    const all = [];
    for (const [place, f] of found.entries()) {
        const from = all.length;
        let time = 0;
        do {
            insist(all.length < frames.length, `the frames after ${from} take ${f.time} ms, longer than those of the source`);
            time += frames[all.length].time;
            all.push({ ...f, place, time: frames[all.length].time });
        } while (time < f.time - 1e-6);
        insist(Math.abs(time - f.time) < 1e-6, `frame ${from} takes ${f.time} ms instead of ${frames[from].time}${all.length > from + 1 ? `, or ${time} with those behind it` : ""}`);
        insist(all.length === from + 1 || all.slice(from).every(g => g.time > 10), `frame ${from} took the place of others, and one of them is too short`);
    }
    return all;
}

/** From the pixels of all frames of a result, those that it shows during each frame of the source */
const duringEach = (pixels, stored, size) => { const all = new Uint32Array(stored.length * size); stored.forEach(({ place = 0 }, k) => all.set(pixels.subarray(place * size, (place + 1) * size), k * size)); return all; };

/** Rare colors may become similar ones of the same picture. No pixel moves by more than 6 levels as one sees it in front of any color, and no square of 8 x 8 by more than
 *  one on average. Alpha does so, too, but it stays 0 or 255. The squares of all changes stay below rule 2 of native/proofs/Spec/Loss.lean, which allows less in squares where the picture
 *  ends. All changes in front of a color are between those in front of eight others, whose channels are 0 or 255. */
function fewerColors(found, pixels, w, quality = 90) {
    const colors = new Set(pixels), sums = new Map(), h = pixels.length / w, allowance = Math.max(1.5, 1 + (100 - quality) / 10), mixed = alpha => alpha > 0 && alpha < 255;
    insist(found.length === pixels.length, `${found.length} pixels instead of ${pixels.length}`);
    pixels.forEach((p, i) => {
        const q = found[i], place = `the pixel (${i % w}, ${Math.floor(i / w)}) is ${hex(q)} instead of ${hex(p)}`, square = (i % w >> 3) + (w + 7 >> 3) * (Math.floor(i / w) >> 3);
        if (p === q) return;
        const [before, now] = [p >>> 24, q >>> 24];
        insist((before === now || mixed(before) && mixed(now)) && colors.has(q), `fewer colors: ${place}`);
        if (!sums.has(square)) sums.set(square, Array.from({ length: 8 }, () => [0, 0, 0, 0]));
        sums.get(square).forEach((sum, ground) => {
            const changes = [0, 1, 2].map(k => (q >>> 8 * k & 255) * now - (p >>> 8 * k & 255) * before - (ground >> k & 1) * 255 * (now - before));
            insist(changes.every(by => Math.abs(by) <= 6 * 255), `too far: ${place}`);
            changes.forEach((by, k) => { sum[k] += by; });
            // The rule is about brightness and both differences of color. The largest channel would be far more for most colors.
            const [r, g, b] = changes.map(by => by / 255), y = 0.299 * r + 0.587 * g + 0.114 * b;
            sum[3] += Math.max(Math.abs(y), Math.abs(b - y) / 1.772, Math.abs(r - y) / 1.402) ** 2;
        });
    });
    for (const [square, all] of sums) for (const [...sum] of all) {
        const power = sum.pop(), across = w + 7 >> 3, n = Math.min(8, w - square % across * 8) * Math.min(8, h - Math.floor(square / across) * 8), most = (8 + (1.75 * allowance - 1) * Math.sqrt(n)) ** 2;
        insist(sum.every(v => Math.abs(v) <= 64 * 255), `the mean of square ${square} moves by ${sum.map(v => (v / 64 / 255).toFixed(2))} levels`);
        insist(power <= most, `the changes of square ${square} with ${n} pixels are ${power.toFixed(0)}, and ${most.toFixed(0)} are allowed`);
    }
}

/** In a file with losses, alpha may move by 6 levels if the quality is known, and never from or to 0 and 255. */
function nearAlpha(found, pixels, w) {
    pixels.forEach((p, i) => {
        const [before, now] = [p >>> 24, found ? found[i] : 255];
        insist(before === now || before > 0 && before < 255 && now > 0 && now < 255 && Math.abs(before - now) <= 6, `alpha of the pixel (${i % w}, ${Math.floor(i / w)}) is ${now} instead of ${before}`);
    });
}

export const properties = {
    ...relations,
    /** A picture without losses is exactly the same, from any file, and the file keeps all rules. With a lower quality, a file without losses can have fewer colors. */
    exact: {
        weight: 14,
        make(random) {
            const { one, often, some } = random, example = still(random, picture(random, often(1) ? { most: 5e5, kind: one(["walk", "walk", "runs", "flat", "mixed", "photo"]) } : { most: often(4) ? 40000 : often(30) ? 6000 : 1200 }));
            return { ...example, options: { ...one([{ quality: 100 }, { quality: 100 }, { quality: 100 }, { format: "png" }, { quality: one([90, 80, 60, 1 + some(99)]) }]), ...often(8) && { careful: 1 } } };
        },
        holds(example, engine) {
            const { source, options } = example, { w, h, pixels } = turned({ ...example, pixels: lit(example.frames[0].pixels, source) }, orientationOf(source));
            const found = shown(engine.convert(fileOf(example, source, engine), options), { ...example, w, h }, options.format), [picture] = found.frames;
            if (hasProfile(source, example.frames[0].pixels) && !options.format?.includes("jpeg")) insist(source.profile in srgb ? !found.profile : saysSame(found.profile, profileOf(source.profile)), "the color profile stays if it isn't that of sRGB, or a short one says the same");
            if (!picture.lossy && isExact(options)) same(seen(picture.pixels), seen(pixels), w, "without losses");
            else if (!picture.lossy) fewerColors(seen(picture.pixels), seen(pixels), w, options.quality);
            else {
                insist(!isExact(options), "the best quality has no losses");
                nearAlpha(picture.alpha, pixels, w);
            }
        },
    },
    /** Soft edges and shadows keep the whole definition of a right result (Loss.lean) in front of every color, if their file has no losses. At quality 100, they are exact. */
    soft: {
        weight: 4,
        make(random) {
            const { one, often, some } = random, [w, h] = sizeFor(random, often(15) ? 12000 : 2500), box = often(25) && { width: 1 + some(w) };
            return { ...still(random, softPicture(random, w, h)), source: plain, options: { ...box, quality: one([95, 90, 90, 80, 80, 60, 30, 100]) } };
        },
        holds(example, engine) {
            const { options } = example, file = fileOf(example, plain, engine), result = engine.convert(file, options), { width: w, height: h } = result, [picture] = readWebp(result.data).frames;
            const pixels = w === example.w && h === example.h ? example.frames[0].pixels : readPng(engine.convert(file, { ...options, format: "png" }).data).frames[0].pixels;
            if (picture.lossy) return nearAlpha(picture.alpha, pixels, w);
            if (isExact(options)) return same(seen(picture.pixels), seen(pixels), w, "without losses");
            fewerColors(seen(picture.pixels), seen(pixels), w, options.quality);
            const bytesOf = list => new Uint8Array(Uint32Array.from(seen(list)).buffer), { need } = compare({ w, h, pixels: bytesOf(pixels) }, { kind: 0, w, h, pixels: bytesOf(picture.pixels) }, options.quality);
            insist(need <= 1, `the errors need ${need.toFixed(3)} of what is allowed`);
        },
    },
    /** In soft shadows, the opacity stays as it is (docs/api.md): where it changes by a few levels from each pixel to the next ones, in a picture where that is so for most
     *  half-transparent pixels. */
    shadow: {
        weight: 2,
        make(random) {
            const { one, between } = random;
            return { ...still(random, shadowPicture(random, between(24, 90), between(24, 90))), source: plain, options: { ...one([{}, {}, { quality: one([95, 90, 80, 60, 30]) }]), ...one([{}, {}, { lossless: false }]) } };
        },
        holds(example, engine) {
            const { w, h, frames: [{ pixels }] } = example, near = (a, b) => Math.abs((a >>> 24) - (b >>> 24)) <= 8 && (b < 0x1000000 || [0, 8, 16].every(k => Math.abs((a >>> k & 255) - (b >>> k & 255)) <= 8));
            let half = 0; const calm = [];
            pixels.forEach((p, i) => {
                const a = p >>> 24, x = i % w;
                if (!a || a === 255) return;
                half++;
                if ([x ? i - 1 : i, x + 1 < w ? i + 1 : i, i - w, i + w].every(k => k < 0 || k >= w * h || near(p, pixels[k]))) calm.push(i);
            });
            if (calm.length < 0.8 * half) return;
            const [picture] = readWebp(engine.convert(fileOf(example, plain, engine), example.options).data).frames, after = i => picture.lossy ? picture.alpha ? picture.alpha[i] : 255 : picture.pixels[i] >>> 24;
            // Next to invisible pixels, a file without losses can still move it: their colors make an edge there.
            const rim = i => [i % w ? i - 1 : i, (i + 1) % w ? i + 1 : i, i - w, i + w].some(k => k >= 0 && k < w * h && pixels[k] < 0x1000000);
            for (const i of calm) insist((!picture.lossy && rim(i)) || after(i) === pixels[i] >>> 24, `in a soft shadow, the alpha of the pixel (${i % w}, ${Math.floor(i / w)}) is ${after(i)} instead of ${pixels[i] >>> 24}`);
        },
    },
    /** The same for an animation: each screen is the same, with the same times. */
    moving: {
        weight: 4,
        make(random) {
            const most = random.often(5) ? 8000 : 900, example = random.often(25) ? turning(random, 2 * most) : movie(random, most);
            return { ...example, source: sourceFor(random, true), options: random.one([{ quality: 100 }, { format: "png" }]) };
        },
        holds(example, engine) {
            const { options } = example, found = shown(engine.convert(fileOf(example, example.source, engine), options), example, options.format);
            // Below the best quality, an animation can leave out small differences.
            if (!isExact(options)) return;
            screensOf(found).forEach((screen, i) => same(seen(screen), seen(screensOf(example)[i]), example.w, `frame ${i}`));
        },
    },
    /** The same pixels in another file give the same result, also one with losses. A smaller one is only the same for all forms of PNG files: the filter for that
     *  depends on the kind of file, and not only on the pixels (see KERNEL_AREA in the readers). */
    alike: {
        weight: 3,
        make(random) {
            const { one, often, some } = random, example = still(random, picture(random, { most: 2500 })), { w, h } = example;
            const box = example.source.kind === "png" && often(80) ? one([{ width: 1 + some(w) }, { height: 1 + some(h) }, { width: 1 + some(w), height: 1 + some(h) }, { width: Math.max(1, w >> 1) }, { width: Math.max(1, w - 1) }]) : {};
            return { ...example, options: { ...one([{ quality: 100 }, { format: "png" }, { quality: one([90, 75, 30]) }, { format: "jpeg", quality: one([95, 90, 80, 40]) }, { format: "baseline-jpeg", quality: 85 }]), ...box } };
        },
        holds(example, engine) {
            const { source, options } = example, { frames: [{ pixels }] } = example;
            const a = engine.convert(fileOf(example, source, engine), options), b = engine.convert(fileOf({ ...example, frames: [{ ...example.frames[0], pixels: seen(pixels) }] }, plainOf(example, source), engine), options);
            const [one, two] = !isExact(options) ? [] : [a, b].map(r => shown(r, { w: b.width, h: b.height, frames: example.frames }, options.format));
            if (one) return same(seen(one.frames[0].pixels), seen(two.frames[0].pixels), one.w, "another file");
            insist(equal(a.data, b.data), `another file gives another result with ${a.data.length} instead of ${b.data.length} bytes`);
        },
    },
    /** A smaller picture is the same in both formats without losses. */
    smaller: {
        weight: 2,
        make(random) {
            const { one, often, some } = random, example = still(random, picture(random, { most: 4000 })), { w, h } = example;
            return { ...example, source: plain, options: one([{ width: 1 + some(w) }, { height: 1 + some(h) }, { width: Math.max(1, w >> 1), height: 1 + some(h) }]) };
        },
        holds(example, engine) {
            const file = fileOf(example, example.source, engine), [a, b] = [{ quality: 100 }, { format: "png" }].map(o => engine.convert(file, { ...o, ...example.options, lossless: undefined })), size = { w: b.width, h: b.height, frames: example.frames };
            const [one, two] = [shown(a, size, "webp"), shown(b, size, "png")];
            same(seen(one.frames[0].pixels), seen(two.frames[0].pixels), b.width, "WebP and PNG");
            // A picture with a single color keeps it. With alpha 1 to 3, its color can move a little, which is less than a 64th of a level on the screen.
            const [first] = example.frames[0].pixels;
            if (example.frames[0].pixels.every(p => p === first)) insist(seen(two.frames[0].pixels).every(p => p === (first < 0x1000000 ? 0 : first) || first >>> 24 < 4 && p >>> 24 === first >>> 24 && [0, 8, 16].every(k => Math.abs((p >>> k & 255) - (first >>> k & 255)) * (first >>> 24) < 4)), `a single color ${hex(first)} becomes ${hex(two.frames[0].pixels[0])}`);
        },
    },
    /** Files with losses from other writers, as another reader sees them. Alpha is exact, and a color may be rounded in another way. */
    photos: {
        weight: 2,
        make(random) {
            const { one, often, some } = random, example = still(random, picture(random, { most: 2500, kind: often(40) ? one(["photo", "walk"]) : undefined })), quality = one([1, 20, 50, 75, 90, 95, 100]);
            const source = one([() => ({ kind: "webp", quality, effort: some(5), alphaQuality: one([100, 50]), preset: one(["default", "photo", "drawing", "text"]) }),
                () => ({ kind: "jpeg", quality, chromaSubsampling: one(["4:4:4", "4:4:4", "4:2:0"]), progressive: often(50), mozjpeg: often(20), gray: often(20), ...often(30) && { orientation: 1 + some(8), exif: { little: often(50), more: one([0, 1, 40, 130]), gap: 2 * some(9), ...often(20) && { other: one(["long", "nine"]) } } } }),
                () => ({ kind: "tiff", quality, chromaSubsampling: "4:4:4", rows: 8 * (1 + some(5)), ...often(50) && { tiled: 16 * (1 + some(3)) } })])();
            return { ...example, source, options: { format: "png" } };
        },
        async holds({ w, h, frames: [{ pixels }], source: { kind, gray, orientation, exif, rows, tiled, ...how }, options }, engine) {
            if (kind === "tiff") return alikeTiff({ w, h, pixels, rows, tiled, how }, options, engine);
            let file = sharp(Buffer.from(pixels.buffer, pixels.byteOffset, pixels.byteLength), { raw: { width: w, height: h, channels: 4 } });
            if (kind === "jpeg") file = file.removeAlpha();
            if (gray) file = file.toColourspace("b-w");
            let data = await file[kind](how).toBuffer();
            if (exif) data = withOrientation(data, orientation, exif);
            await alike(data, options, engine, kind === "jpeg" && how.chromaSubsampling !== "4:4:4" && !gray, false, 4, exif?.other ? 1 : orientation);
        },
    },
    /** JPEG files with the same levels give the same result, however these are coded, also for smaller pictures. Large files are read in a faster way. */
    coded: {
        weight: 0.5,
        make(random) {
            const { one, often, some, between } = random, levels = often(30), large = often(levels ? 25 : 15), size = large ? [between(260, 420), between(260, 420)] : [between(1, 90), between(1, 90)], [w, h] = size;
            const example = still(random, picture(random, { size, opaque: true, kind: one(["photo", "walk", "noise", "mixed", "text", "gradient"]) }));
            const source = !levels ? { kind: "jpeg", quality: one([30, 75, 90, 97]), chromaSubsampling: one(["4:4:4", "4:2:0"]), gray: often(15) } : { kind: "levels", factors: one([[[1, 1]], [[2, 2]], [[2, 1]], [[1, 2]], [[3, 1], [2, 1]], [[1, 3], [1, 2]], [[3, 2], [2, 1], [1, 2]]]), interval: one([0, 1, 7, 64, 100]), number: some(2 ** 32) };
            return { ...example, source, options: { ...one([{ quality: 100 }, { format: "png" }, { quality: 80 }, { format: "jpeg", quality: 85 }]), ...often(65) && { width: Math.max(1, one([w >> 1, w >> 2, w >> 3, 1 + some(w)])) } } };
        },
        async holds({ w, h, frames: [{ pixels }], source, options }, engine) {
            let files;
            if (source.kind === "levels") {
                jpegChance.again(source.number);
                const factors = [0, 1, 2].map(k => source.factors[k] ?? [1, 1]), all = w * h < 1e4 ? fixedPicture(factors, { w, h }) : largeLevels[factors] ??= fixedPicture(factors, { w: 344, h: 296 });
                files = [[0, together, 0], [0, together, source.interval], ...w * h < 1e4 ? [[0, apart(3), source.interval], [2, progression, source.interval]] : []].map(how => fixedFile(all, ...how));
            } else {
                const { kind, gray, ...how } = source, raw = sharp(Buffer.from(pixels.buffer, pixels.byteOffset, pixels.byteLength), { raw: { width: w, height: h, channels: 4 } }).removeAlpha();
                const code = more => (gray ? raw.clone().toColourspace("b-w") : raw.clone()).jpeg({ ...how, ...more }).toBuffer();
                files = await Promise.all([{ optimiseCoding: false }, { optimiseCoding: true }, { progressive: true }].map(code));
            }
            const [first, ...others] = files.map(file => engine.convert(file, options));
            others.forEach((r, i) => {
                if (equal(first.data, r.data)) return;
                // A file with several scans is read in another way, so a result with losses can be a little different.
                if (!isExact(options)) return;
                const [a, b] = [first, r].map(({ data }) => seen(read(data, options.format).frames[0].pixels));
                same(b, a, first.width, `the coding ${i + 1}`);
            });
        },
    },
    /** Files with everything that the formats allow, also what no program writes. The example only has the number for the writer, since nobody can make such a file smaller. */
    rare: {
        weight: 2,
        make(random) {
            const { some, one, between } = random;
            return { w: between(1, 40), h: between(1, 40), frames: [], source: { kind: one(["vp8", "vp8", "jpeg"]), number: some(2 ** 32) }, options: { format: "png" } };
        },
        async holds({ w, h, source: { kind, number }, options }, engine) {
            if (kind === "vp8") {
                vp8Chance.again(number);
                return alike(webp(write(number & 3 ? randomFrame() : filled(frame(w, h, { quantizer: [number >>> 8 & 127, null, null, null, null, null] })))), options, engine);
            }
            jpegChance.again(number);
            const { file, want } = randomFile(w, h, true), [first, ...others] = want.components, full = others.every(c => c.across === first.across && c.down === first.down);
            // Programs also put something of their own between samples of brightness, if another component has more of them.
            if (others.some(c => c.across > first.across || c.down > first.down)) return;
            // Other programs don't know all of these files, and make progressive ones smoother if something is missing.
            if (want.bits === 8 && want.components.length !== 4 && (!want.progressive || isComplete(file, want.components.length))) await alike(file, options, engine, !full, true, 6);
        },
    },
    /** A picture of the size and kind that people have, from the encoder of another program, looks as another reader sees it. */
    sized: {
        weight: 0.3,
        make(random) {
            const { some, one, often } = random, [w, h] = sidesFor(random, often(10) ? 2.4e6 : 4e5), clear = often(20);
            return { w, h, frames: [], source: { ...writerFor(random, clear), look: one(looks), number: some(2 ** 32), clear }, options: { format: "png" } };
        },
        async holds(example, engine) {
            const { w, h, source, options } = example, file = await shotFile(example);
            if (tooLarge(file)) return;
            const wanted = await other(file, true), found = readPng(engine.convert(file, options).data).frames[0];
            if (!wanted) return; // sharp doesn't read each TIFF file that it writes.
            insist(found.w === w && found.h === h && wanted.length === w * h, `the picture has ${found.w} × ${found.h} pixels`);
            if (keepsAll(source)) same(seen(found.pixels), seen(wanted), w, "a file without losses");
            else close(found.pixels, wanted, w, hasHalf(source));
        },
    },
    /** A smaller one has the same light everywhere, whatever way the reader takes to it. */
    reduced: {
        weight: 0.5,
        make(random) {
            const { some, one, often, between } = random, [w, h] = sidesFor(random, often(10) ? 2.4e6 : 4e5), clear = often(20), part = n => Math.max(1, one([n >> 1, n >> 2, n >> 3, (n >> 1) + 1, 3 * n >> 2, 1 + some(n), between(1, Math.min(n, 100))]));
            return { w, h, frames: [], source: { ...writerFor(random, clear), look: one(looks), number: some(2 ** 32), clear }, options: { format: "png", ...one([{ width: part(w) }, { width: part(w) }, { height: part(h) }, { width: part(w), height: part(h) }]), ...often(20) && { careful: 1 } } };
        },
        async holds(example, engine) {
            const { w, h, source, options } = example, file = await shotFile(example);
            if (tooLarge(file)) return;
            const wanted = await other(file, true), result = engine.convert(file, options), found = readPng(result.data).frames[0];
            insist(found.w === result.width && found.h === result.height && found.w <= w && found.h <= h, `the result has ${found.w} × ${found.h} pixels`);
            const why = wanted && await lightWrong(found, { w, h, pixels: wanted }, file, { half: hasHalf(source) });
            insist(!why, why);
        },
    },
    /** What cameras, phones and editors add to a file changes nothing: the result has the same bytes. */
    dressed: {
        weight: 0.5,
        make(random) {
            const { some, one, often } = random, [w, h] = sidesFor(random, often(5) ? 1e6 : 6e4), clear = often(20);
            return { w, h, frames: [], source: { ...writerFor(random, clear), look: one(looks), number: some(2 ** 32), clear }, options: { ...one([{ format: "png" }, { quality: 80 }, { quality: 100 }, { format: "jpeg", quality: 85 }]), ...often(50) && { width: Math.max(1, one([w >> 1, w >> 2, 1 + some(w)])) } } };
        },
        async holds(example, engine) {
            const { source, options } = example, file = await shotFile(example), kind = file.toString("latin1", 0, 2);
            if (kind === "II" || kind === "MM") return; // a tag more is another file for the tests of tiffs.mjs
            const [a, b] = [file, dressed(file, source.number)].map(file => engine.convert(file, options).data);
            insist(equal(a, b), `the result has ${b.length} instead of ${a.length} bytes`);
        },
    },
    /** A module that has converted other pictures, and this one, gives the same bytes as a new one. Nothing of a picture before may be left. */
    fresh: {
        weight: 1,
        make(random) {
            const { some, one, often, between } = random, [w, h] = often(70) ? [between(500, 1600), between(2, 250)] : sidesFor(random, 2e5), clear = often(15), writer = often(45) ? { kind: "png", compressionLevel: 1, progressive: often(60), ...often(30) && { palette: true } } : writerFor(random, clear);
            return { w, h, frames: [], source: { ...writer, look: one(["drawing", "screen", ...looks]), number: some(2 ** 32), clear }, options: { ...one([{ format: "png" }, { quality: 80 }, { format: "jpeg", quality: 85 }]), ...often(85) && { width: Math.max(1, one([w >> 1, 360, between(w >> 2, w), between(w >> 1, w)])) } } };
        },
        async holds(example, engine) {
            const { options } = example, file = await shotFile(example), wanted = await engine.first(file, options);
            for (const time of ["the first time", "again"]) insist(equal(engine.convert(file, options).data, wanted), `a new module gives another result than one that converts this picture ${time} after others`);
        },
    },
    /** Each screen of an animation from the encoder of another program is what another reader shows, also if it gets smaller. */
    played: {
        weight: 0.3,
        make(random) {
            const { some, one, often, between } = random, [w, h] = sidesFor(random, often(15) ? 9e4 : 1.5e4), clear = often(25);
            return { w, h, frames: [], source: { ...filmerFor(random), number: some(2 ** 32), count: between(2, often(20) ? 25 : 8), clear }, options: { format: "png", ...often(50) && { width: Math.max(1, one([w >> 1, w >> 2, 1 + some(w)])) } } };
        },
        async holds({ w, h, source, options }, engine) {
            const { number, count, clear, ...how } = source, random = ownChance(number, 0), times = Array.from({ length: count }, () => 10 * random.between(2, 50)), file = await filmed(recorded(random, w, h, count, clear), how, times);
            if (clearsToColor(file)) return;
            // An encoder makes one frame of several that look the same. A result does the same, but knows less about losses.
            const theirs = cut(await other(file, false, true), w * h), result = engine.convert(file, options), found = readPng(result.data), all = screensOf(found), about = await sharp(file, { animated: true }).metadata();
            const ends = list => { let sum = 0; return list.map(v => sum += v); }, before = ends(about.delay ?? [0]), after = ends(found.frames.map(f => f.time ?? 0));
            insist(before.length === theirs.length && after.length === all.length, "the readers find all frames");
            if (after.length > 1) insist(Math.abs(after.at(-1) - before.at(-1)) < 1e-3, `the animation takes ${after.at(-1)} ms instead of ${before.at(-1)}`);
            for (const [k, wanted] of theirs.entries()) {
                const at = after.length > 1 ? after.findIndex(end => end >= before[k] - 1e-3) : 0, screen = all[at], what = `screen ${k}`;
                if (result.width === w && result.height === h) {
                    // Programs round differently if faint pixels lie over others.
                    if (keepsAll(how) && (how.kind === "gif" || !clear)) same(seen(screen), seen(wanted), w, what);
                    else close(screen, wanted, w, true, what, 5);
                } else { const why = await lightWrong({ w: result.width, h: result.height, pixels: screen }, { w, h, pixels: wanted }, Buffer.alloc(20), { half: hasHalf(how) }); insist(!why, `${what}: ${why}`); }
            }
        },
    },
    /** A TIFF file shows the light that TIFF 6.0 gives to its samples, whatever these are and however they are stored. The nearest level is at most a half away. */
    samples: {
        weight: 3,
        make: ({ one, some }) => ({ w: 1, h: 1, frames: [], source: { kind: one(tiffKinds), number: some(2 ** 32) }, options: { format: "png" } }),
        holds({ source: { kind, number }, options }, engine) {
            const { file, plain, known, w, h, orientation = 1, kind: about } = tiffOf(kind, ownChance(number, 0)), found = readPng(engine.convert(file, options).data).frames[0];
            const all = plain && !known ? readPng(engine.convert(plain, options).data).frames[0].pixels : undefined, places = turned({ w, h, pixels: Uint32Array.from({ length: w * h }, (_, i) => i) }, orientation);
            insist(found.w === places.w && found.h === places.h, `${about}: the picture has ${found.w} × ${found.h} pixels`);
            places.pixels.forEach((from, i) => {
                const p = found.pixels[i], a = p >>> 24, place = `${about}: the pixel (${i % found.w}, ${Math.floor(i / found.w)}) is ${hex(p)}`;
                if (all) return insist(p === all[from] || a === 0 && all[from] < 0x1000000, `${place} instead of ${hex(all[from])}`);
                const [r, g, b, alpha] = known[from], light = [r, g, b].map(v => v * 255 / (alpha || 1));
                insist(Math.abs(a - alpha) < 0.501 && (!a || light.every((v, k) => Math.abs((p >>> 8 * k & 255) - v) < 0.501)), `${place} instead of ${[...light, alpha].map(v => v.toFixed(2))}`);
            });
        },
    },
    /** A JPEG file with samples instead of waves shows exactly these. */
    unwaved: {
        weight: 0.5,
        make(random) {
            const { some, often, between } = random, example = still(random, picture(random, { most: 1500, opaque: true }));
            return { ...example, source: { kind: "arithmetic", predictor: between(1, 7), gray: often(50) }, options: { format: "png" } };
        },
        holds({ w, h, frames: [{ pixels }], source: { predictor, gray }, options }, engine) {
            const planes = (gray ? [0] : [0, 8, 16]).map(k => Uint8Array.from(pixels, p => p >>> k)), found = readPng(engine.convert(arithmeticFile(planes, w, h, predictor), options).data).frames[0];
            same(found.pixels, gray ? pixels.map(p => (0xff000000 | (p & 255) * 0x10101) >>> 0) : pixels, w, "samples of a JPEG file");
        },
    },
    /** The colors that nobody sees change nothing, not even the size of the result. Only PNG files and WebP files with the best quality can keep them. */
    hidden: {
        weight: 16,
        make(random) {
            const { one, often, some } = random, moving = often(30), example = moving ? { ...often(30) ? turning(random, 1500) : movie(random, 700) } : still(random, picture(random, { most: often(30) ? 9000 : 2500 })), { w, h } = example;
            // Something has to be transparent, and then stay so.
            for (const f of example.frames) if (often(moving ? 60 : 90)) { const part = one([1, 1, 4]), [x, y] = [Math.floor(some(f.w) / part), Math.floor(some(f.h) / part)]; f.pixels.forEach((_, i) => { if (i % f.w >= x && i / f.w >= y) f.pixels[i] = 0; }); }
            return { ...example, source: { kind: "hidden", number: some(2 ** 32), way: one(["noise", "one", "few", "frames", "spots", "spots", "spots", "spots"]), ...!moving && often(40) && { tiff: true } },
                options: { ...one([{ quality: one([95, 90, 80, 50]) }, { quality: one([90, 80]) }, { quality: one([95, 90]) }, { quality: 95 }, one([{ quality: 100 }, { format: "png" }, ...moving ? [] : [{ format: "jpeg", quality: 85 }]])]), ...often(40) && one([{ width: Math.max(1, w >> 1) }, { width: 1 + some(w) }, { height: 1 + some(h) }]) } };
        },
        holds(example, engine) {
            const { source: { number, way, tiff }, options } = example, random = ownChance(number, 0), color = random.some(2 ** 24);
            const files = [() => 0, k => way === "frames" ? color + k * 0x10305 & 0xffffff : way === "one" ? color : way === "few" ? color ^ random.some(2) : way === "spots" ? random.some(50) ? 0 : color : random.some(2 ** 24)].map(hide =>
                (tiff ? tiffFile : pngFile)({ ...example, frames: example.frames.map((f, k) => ({ ...f, pixels: f.pixels.map(p => p < 0x1000000 ? hide(k) : p) })) }, tiff ? {} : [6, 8]));
            const [a, b] = files.map(file => engine.convert(file, options).data);
            if (isExact(options)) {
                const [now, before] = [a, b].map(data => screensOf(read(data, options.format)));
                return now.forEach((screen, k) => same(seen(screen), seen(before[k]), example.w, `frame ${k} with other hidden colors`));
            }
            if (equal(a, b)) return;
            insist(a.length === b.length, `hidden colors change the size from ${a.length} to ${b.length} bytes`);
            throw new Error("hidden colors change the result");
        },
    },
    /** A profile that says the same as sRGB changes no byte of any result, and every other one stays, or a short one says the same. */
    profiles: {
        weight: 2,
        make(random) {
            const { one, often } = random, kind = one(["png", "jpeg", "webp", "tiff"]), moving = (kind === "png" || kind === "webp") && often(40), example = moving ? movie(random, 400) : still(random, picture(random, { most: 1500, opaque: kind === "jpeg" || often(50) }));
            return { ...example, source: { kind, profile: one(Object.keys(often(50) ? srgb : profiles)) }, options: { ...one([{ quality: 100 }, { quality: 80 }, { format: "png" }, ...moving ? [] : [{ format: "jpeg", quality: 80 }, { format: "baseline-jpeg", quality: 90 }]]), ...often(30) && { width: 7 } } };
        },
        async holds(example, engine) {
            const { w, h, frames, source: { kind, profile: name }, options } = example, { pixels } = frames[0], profile = profileOf(name);
            const file = kind === "jpeg" ? await sharp(Buffer.from(pixels.buffer, pixels.byteOffset, pixels.byteLength), { raw: { width: w, height: h, channels: 4 } }).removeAlpha().jpeg({ quality: 90 }).toBuffer() :
                kind === "webp" ? Buffer.from(engine.convert(fileOf(example, plain, engine), { quality: 100 }).data) : fileOf(example, { kind }, engine);
            const [without, found] = [file, withProfile(file, profile)].map(file => Buffer.from(engine.convert(file, options).data));
            if (name in srgb) insist(equal(without, found), `a profile of sRGB ${name} changes the result from ${without.length} to ${found.length} bytes`);
            else if (options.format !== "png" || frames.length < 2) insist(saysSame(profileIn(found), profile), `the profile ${name} stays`);
        },
    },
    /** What doesn't count in a file changes nothing: notes, unknown parts, a color behind an animation, and a profile that comes too late or where another one was before. */
    unused: {
        weight: 1,
        make(random) {
            const { one, often, some } = random, kind = one(["jpeg", "jpeg", "webp"]), example = kind === "webp" ? movie(random, 500) : still(random, picture(random, { most: 1500, opaque: true }));
            return { ...example, source: { kind, progressive: often(60), profile: often(70) ? 4 * some(30) : undefined, late: often(70) ? 4 * some(30) : undefined, place: some(12), notes: often(50), color: some(2 ** 32) }, options: one([{ quality: 100 }, { quality: 80 }]) };
        },
        async holds(example, engine) {
            const { w, h, source: { kind, progressive, profile, late, place, notes, color }, options } = example;
            let files;
            if (kind === "webp") {
                const plainFile = Buffer.from(engine.convert(fileOf(example, plain, engine), { quality: 100 }).data), at = plainFile.indexOf("ANIM"), more = Buffer.from("NOTE\x04\0\0\0text", "latin1");
                const other = notes ? Buffer.concat([plainFile, more]) : Buffer.from(plainFile);
                other.writeUInt32LE(other.length - 8, 4);
                if (at > 0) other.writeUInt32LE(color, at + 8);
                files = [plainFile, other];
            } else {
                const { pixels } = example.frames[0], parts = split(await sharp(Buffer.from(pixels.buffer, pixels.byteOffset, pixels.byteLength), { raw: { width: w, height: h, channels: 4 } }).removeAlpha().jpeg({ progressive, quality: 90 }).toBuffer());
                const last = parts.findLastIndex(part => part[1] === 0xda), own = profile === undefined ? [] : [icc(profileOf(profile), [1], 1)], note = notes ? [segment(0xfe, "note"), segment(0xe7, "other")] : [];
                // In front of the last scan, any place is right for a profile.
                const at = 2 + place % (last - 1);
                files = [[parts[0], ...own, ...parts.slice(1)], [...parts.slice(0, at), ...own, ...note, ...parts.slice(at, last + 1), ...late === undefined ? [] : [icc(Buffer.concat([profileOf(late), Buffer.from("late")]), [1], 1)], ...note, ...parts.slice(last + 1)]].map(list => bytes(...list));
            }
            const [a, b] = files.map(file => engine.convert(file, options).data);
            insist(equal(a, b), `what doesn't count changes the result from ${a.length} to ${b.length} bytes`);
        },
    },
    /** No square of 8 × 8 pixels of a JPEG file gets much brighter or darker, or loses more than its quality allows. Gray pictures show it without other errors. */
    squares: {
        weight: 3,
        make(random) {
            const { one, between, some, often } = random, most = often(25) ? 24 : 5, size = [8 * between(1, most), 8 * between(1, most)], example = still(random, picture(random, { size, opaque: true }));
            const levels = often(60) ? Array.from({ length: between(2, 5) }, () => one([0, 255, 255, some(256)])) : undefined, mostly = often(50), [w] = size;
            // In each square, an edge of white or black can go through some gray, or both are mixed.
            const edges = often(40) ? Array.from({ length: size[0] * size[1] / 64 }, () => ({ a: between(-4, 3), b: between(-4, 3), from: between(-16, 15), end: one([0, 255, 255]), gray: some(256), mixed: often(60) && some(2 ** 32) })) : undefined;
            example.frames[0].pixels = example.frames[0].pixels.map((p, i) => (0xff000000 | (edges ? edgeAt(edges, i % w, Math.floor(i / w), w) : levels ? levels[mostly && p % 7 ? 0 : (p ^ p >>> 9) % levels.length] : p & 255) * 0x10101) >>> 0);
            return { ...example, source: plain, options: { format: one(["jpeg", "baseline-jpeg"]), quality: one([between(3, 8), between(1, 12), between(1, 100)]) } };
        },
        async holds(example, engine) {
            const { w, h, frames: [{ pixels }], options } = example;
            if (w % 8 || h % 8 || pixels.some(p => p < 0xff000000)) return;
            const found = await other(engine.convert(fileOf(example, plain, engine), options).data);
            for (let y = 0; y < h; y += 8) for (let x = 0; x < w; x += 8) {
                const [now, before] = [found, pixels].map(list => Float64Array.from({ length: 64 }, (_, i) => (list[(y + (i >> 3)) * w + x + i % 8] & 255) - 128));
                // A decoder cuts what is behind white and black, so the square in the file can be brighter where this one is white, and darker where it's black.
                const black = now.includes(-128), white = now.includes(127), { mean, waves } = black || white ? { mean: Math.max(black ? 0 : change(now, before, options.quality), white ? 0 : -change(now, before, options.quality)), waves: 0 } : losses(now, before, options.quality);
                insist(mean <= 1 && waves <= 1, `the square at (${x}, ${y}) has ${mean.toFixed(2)} of the change of its mean that is allowed, and lost ${waves.toFixed(2)} of its waves`);
            }
        },
    },
    /** optimize() gives the result of convert(), or the source if that isn't larger. */
    smallest: {
        weight: 1,
        make(random) {
            const { often, one, between } = random, example = often(70) ? movie(random, one([4, 30, 300]), one([between(2, 6), between(7, 40)])) : still(random, picture(random, { most: 200 }));
            // Often, a hole only appears near the end, when most of the file is written.
            if (often(50)) example.frames.slice(0, -2).forEach(f => { f.gone = 0; });
            return { ...example, source: { ...often(70) ? { kind: "gif", shared: often(60), ...often(40) && { spare: one([20, 250]) } } : sourceFor(random, true), above: one([1, 1, 5, 100]) }, options: { quality: one([100, 90, 80, 50]) } };
        },
        async holds(example, engine) {
            const { source: { above, ...source }, options } = example, first = fileOf(example, source, engine), { data } = engine.convert(first, options);
            // A comment makes a GIF file larger, so that its size is just above that of the result.
            const file = first[0] === 0x47 && data.length + above >= first.length + 5 ? padded(first, data.length + above) : first, best = await engine.optimize(file, options);
            insist(equal(best, data.length < file.length ? data : file), `optimize() gives ${best.length} bytes, and convert() ${data.length} for a file with ${file.length}`);
        },
    },
    /** An SVG file looks as in another program, also when it is cleaned. The size that is asked for gives the same as a file with this size. */
    drawn: {
        weight: 3,
        make(random) {
            const { between, often, one } = random, large = often(5), [w, h] = [0, 1].map(() => large ? between(200, 420) : between(8, 72));
            // The outline of a shape with more than 2^16 pixels is kept for several bands of rows.
            const own = often(25);
            return { w, h, frames: [], source: { kind: "svg", ...own && { own }, parts: drawing(random, w, h, own) }, options: { ...one([{ quality: 100 }, { format: "png" }]), ...often(30) && { width: one([w >> 1, 2 * w, between(4, 120)]) } } };
        },
        async holds(example, engine) {
            const { w, h, options } = example, file = svgOf(example), [result, all] = [options, { format: "png" }].map(o => engine.convert(file, { ...o, drawn: true })), pixels = readPng(all.data).frames[0].pixels;
            const { most, place, mean } = example.source.own || othersDiffer(example.source.parts) ? { most: 0, mean: 0 } : apartBy(pixels, await drawnByOthers(example), w, h);
            // Another program has other edges, and is wrong for some lines that turn back.
            insist(most < (example.source.parts.some(part => /stroke|filter/.test(part)) ? 130 : 75) && mean < 20, `around the pixel (${place % w}, ${Math.floor(place / w)}), the drawing differs by ${most.toFixed(0)} levels from that of librsvg, and by ${mean.toFixed(1)} on average`);
            if (all.vector) same(readPng(engine.convert(Buffer.from(all.vector), { format: "png", drawn: true }).data).frames[0].pixels, pixels, w, "the cleaned file");
            // Only the lower part, whose rows are painted in other bands then. What is covered has 8 steps, and a single pixel can get the next one. Filters round differently, and so do the places in an image with sharp pixels.
            const top = h >> 1;
            if (top && !example.source.parts.some(part => /filter|pixelated/.test(part))) {
                const lower = Buffer.from(file.toString().replace(/height="\d+" viewBox="0 0 (\d+) \d+"/, `height="${h - top}" viewBox="0 ${top} $1 ${h - top}"`)), part = readPng(engine.convert(lower, { format: "png", drawn: true }).data).frames[0].pixels;
                insist(apartBy(part, pixels.subarray(w * top), w, h - top, 1).most < 25, "the lower half looks different on its own");
            }
            const wanted = { w: result.width, h: result.height }, sized = Buffer.from(file.toString().replace(/width="\d+" height="\d+"/, `width="${wanted.w}" height="${wanted.h}" preserveAspectRatio="none"`));
            const [a, b] = [result.data, engine.convert(sized, { ...options, width: 0, drawn: true }).data].map(data => shown({ data, width: wanted.w, height: wanted.h, frames: 1 }, { ...wanted, frames: [0] }, options.format).frames[0].pixels);
            insist(apartBy(seen(a), seen(b), wanted.w, wanted.h).most < 6, "the size that is asked for gives another drawing than a file with this size");
        },
    },
    /** An SVG file inside of another one looks like an svg element with the same content, and nothing outside of its view box is seen. Both have the same ids, but different things behind them. */
    inner: {
        weight: 1,
        make(random) {
            const { between, often, one } = random, [w, h, across, down] = [0, 1, 2, 3].map(() => between(8, 72)), own = often(25);
            const place = `x="${between(-9, w >> 1)}" y="${between(-9, h >> 1) + one([0, 0.5])}" width="${between(4, w)}" height="${between(4, h)}"${one(["", ' preserveAspectRatio="none"', ' preserveAspectRatio="xMinYMax slice"', ' preserveAspectRatio="xMaxYMid meet"'])}${one(["", "", ' transform="rotate(20)"', ' transform="matrix(.9 .2 -.3 1.1 4 -2)"'])}`;
            return { w, h, frames: [], source: { kind: "svg", ...own && { own }, across, down, place, around: drawing(random, w, h, own, between(1, 2)), parts: drawing(random, across, down, own, between(1, 3)) }, options: { format: "png", ...often(30) && { width: one([2 * w, between(4, 120)]) } } };
        },
        holds(example, engine) {
            const { source: { across = 20, down = 20, place, around, parts }, options } = example, view = `viewBox="0 0 ${across} ${down}"`, content = parts.join("\n").replace(/<image[^>]*svg\+xml[^>]*>/g, ""), draw = text => engine.convert(svgOf({ ...example, source: { parts: [...around, text] } }), { ...options, drawn: true });
            const image = draw(`<image ${place} href="data:image/svg+xml;base64,${Buffer.from(`<svg xmlns="http://www.w3.org/2000/svg" ${view}>${content}</svg>`).toString("base64")}"/>`);
            // Only one of both edges cuts, or the pixels on it get fainter twice.
            const cut = [' overflow="visible"', ""]; if (place.includes("slice")) cut.reverse();
            const element = draw(`<g style="isolation:isolate"><svg ${place} ${view}${cut[0]}><svg width="${across}" height="${down}"${cut[1]}>${content.replace(/(\bid="|url\(#|href="#|<style>\.|class=")/g, "$1inner")}</svg></svg></g>`), [a, b] = [image, element].map(({ data }) => readPng(data).frames[0].pixels);
            // A filter moves things by whole pixels, and half of one can become either.
            insist(a.length === b.length && (/feOffset|feDropShadow/.test(content) || apartBy(a, b, image.width, image.height, 1).most < 25), "an SVG file in a drawing differs from an svg element");
            if (image.vector) same(readPng(engine.convert(Buffer.from(image.vector), { ...options, drawn: true }).data).frames[0].pixels, a, image.width, "the cleaned file");
        },
    },
    /** A drawing stays the same if its values come from variables: whole values or a part of them, from around the drawing or from a style sheet, and through other variables. */
    variables: {
        weight: 1,
        make(random) {
            const { between, often, some } = random, [w, h] = [0, 1].map(() => between(8, 72)), own = often(25);
            return { w, h, frames: [], source: { kind: "svg", ...own && { own }, number: some(2 ** 32), parts: drawing(random, w, h, own) }, options: { format: "png" } };
        },
        holds(example, engine) {
            const { source: { number, parts } } = example, { some, often } = ownChance(number, 0), set = [], draw = parts => engine.convert(svgOf({ ...example, source: { parts } }), { ...example.options, drawn: true }).data;
            const names = /(?<=[\s;"])(fill|stroke|opacity|fill-opacity|stroke-opacity|stroke-width|stroke-dasharray|stroke-linecap|stroke-linejoin|stop-color|stop-opacity|flood-color|flood-opacity|filter|clip-path|mask|mix-blend-mode|transform|fill-rule|display|visibility)(="|:)([^";{}<>]+)/g;
            let count = 0;
            const variable = value => {
                const name = `--${"aB"[some(2)]}${count++}`, kind = some(4), other = `--${name.slice(2)}x`;
                // One that nobody sets, one that is set here, and one that stands for another one
                if (!kind) return `var(${name}, ${value})`;
                set.push(...kind === 1 ? [[other, value], [name, `var(${other})`]] : [[name, value]]);
                return `var( ${name}${kind === 2 ? ", red" : ""})`;
            };
            const changed = parts.map(part => part.replace(/<image[^>]*>/g, m => m.replaceAll(" ", "\0")).replace(names, (all, name, sign, value) => {
                if (often(40)) return all;
                const inside = /^(rgba?|hsla?)\((.*)\)$/.exec(value);
                return name + sign + (inside && often(50) ? `${inside[1]}(${variable(inside[2])})` : variable(value));
            }).replaceAll("\0", " ")), css = set.map(([name, value]) => `${name}:${value}`).join(";");
            const around = often(50) ? [`<g style="${css}">`] : [`<style>.v${some(9)},svg{${css}}</style><g>`];
            same(readPng(draw([[...around, ...changed, "</g>"].join("")])).frames[0].pixels, readPng(draw([["<g>", ...parts, "</g>"].join("")])).frames[0].pixels, example.w, "the drawing with variables");
        },
    },
    /** Recordings in the size of a screen. From 2^19 pixels on, each lossy frame of a WebP file is written on its own. */
    recorded: {
        weight: 0.05,
        make({ one, some, between, often }) {
            return { w: between(700, 1100), h: between(500, 800), frames: [], source: { kind: one(["gif", "png"]), number: some(2 ** 32) }, options: { quality: one([90, 80, 50]), ...often(30) && { width: between(200, 1000) } } };
        },
        async holds({ w, h, source: { kind, number }, options }, engine) {
            const { some, between, one } = ownChance(number, 0), ground = Array.from({ length: 40 }, () => 0xff000000 + some(2 ** 24)), side = one([16, 50, 200]), first = Uint32Array.from({ length: w * h }, (_, i) => ground[(Math.floor(i % w / side) * 7 + Math.floor(i / w / side) * 11) % 40]), frames = [first];
            // A window opens, something small moves, or everything changes.
            for (let k = between(1, 3); k--;) {
                const pixels = frames.at(-1).slice(), [across, down] = one([[w, h], [w >> 1, h >> 1], [30, 20]]), x = some(w - across + 1), y = some(h - down + 1), [a, b] = [some(2 ** 24), some(2 ** 24)];
                for (let j = y; j < y + down; j++) for (let i = x; i < x + across; i++) pixels[j * w + i] = 0xff000000 + ((i >> 3) + (j >> 4) & 1 ? a : b);
                frames.push(pixels);
            }
            const movie = { w, h, plays: 0, frames: frames.map(pixels => ({ x: 0, y: 0, w, h, time: 50, gone: 0, blend: false, pixels })) }, file = fileOf(movie, { kind }, engine);
            const result = engine.convert(file, options), exact = screensOf(readPng(engine.convert(file, { ...options, format: "png", lossless: undefined }).data)), found = await other(result.data, false, true), size = result.width * result.height;
            insist(found.length === size * frames.length, `${found.length / size} frames instead of ${frames.length}`);
            exact.forEach((screen, k) => {
                let off = 0;
                // Colors have half as many columns and rows.
                for (let i = 0; i < size; i++) off += Math.abs([0.299, 0.587, 0.114].reduce((sum, v, b) => sum + v * ((screen[i] >>> 8 * b & 255) - (found[k * size + i] >>> 8 * b & 255)), 0));
                insist(off / size < 10, `the brightness of frame ${k} is off by ${(off / size).toFixed(1)} levels on average`);
            });
        },
    },
    /** Large files inside the limits of docs/api.md are never refused, and a result of a few pixels has the right colors. These take long, so there are few of them. */
    large: {
        weight: 0.03,
        make(random) {
            const { one, some, often, between } = random, kind = one(["png", "gif", "bmp", "webp", "webp"]), bits = one([1, 8, 24]);
            // The limits of docs/api.md. A BMP file with 24 bits is at the limit for bytes before, and WebP files are also results of ours.
            const most = { png: 12e6, gif: 12e6, bmp: bits === 24 ? 2.7e6 : 4194304, webp: 2.4e6 }[kind];
            const w = one([8192, between(1500, 8192), between(700, 3000)]), h = Math.min(8192, Math.floor((often(30) ? most : between(1e6, Math.min(most, 3e6))) / w));
            return { w, h, frames: [], source: { kind, number: some(2 ** 24), side: one([w, w >> 1, 100, 16]), bits }, options: { ...one([{ quality: 100 }, { format: "png" }]), width: between(8, 60) } };
        },
        async holds(example, engine) {
            const { w, h, source: { kind, number, side, bits }, options } = example, colors = [0xff000000 + number, 0xffffffff - number], lossless = kind === "webp";
            // A lossless WebP file gets some noise, or it would only be a few copies.
            const pixels = squares(w, h, side, colors, lossless ? number : undefined), files = [];
            if (lossless) {
                // The same pixels from two writers
                const raw = sharp(Buffer.from(pixels.buffer), { raw: { width: w, height: h, channels: 4 } });
                files.push(await raw.webp({ lossless: true, effort: 0 }).toBuffer(), engine.convert(largeFile("png", 24, w, h, pixels, colors), { quality: 100 }).data);
            } else files.push(largeFile(kind, bits, w, h, pixels, colors));
            const [first, second] = files.map(file => engine.convert(file, options)), found = read(first.data, options.format).frames[0].pixels;
            if (second) same(read(second.data, options.format).frames[0].pixels, found, first.width, "the same pixels from another writer");
            // The mean color stays, up to the rounding and a few rings around edges.
            insist(found.every(p => p >= 0xff000000), "an opaque picture stays opaque");
            for (const k of [0, 8, 16]) {
                const mean = list => { let sum = 0; for (let i = 0; i < list.length; i++) sum += list[i] >>> k & 255; return sum / list.length; }, now = mean(found), before = mean(pixels);
                insist(Math.abs(now - before) < 3 + Math.abs((colors[0] >>> k & 255) - (colors[1] >>> k & 255)) / 12, `the mean of channel ${k / 8} is ${now.toFixed(1)} instead of ${before.toFixed(1)}`);
            }
        },
    },
    /** A result with losses is still the same picture, and another reader takes it without a complaint. Most come from photos and get smaller, which has ways of its own. */
    lossy: {
        weight: 2,
        make(random) {
            const { one, often, some, between } = random, photo = often(55), large = photo && often(10), example = still(random, picture(random, { most: 2500, ...large && { size: [between(260, 420), between(200, 400)] }, opaque: photo, kind: photo || often(50) ? one(["photo", "walk", "gradient", "flat"]) : undefined })), { w, h } = example;
            const source = photo ? one([{ kind: "jpeg", quality: one([50, 80, 90, 97]), chromaSubsampling: one(["4:4:4", "4:2:0", "4:2:0"]), progressive: often(30), ...often(30) && { orientation: 1 + some(8) } }, { kind: "webp", quality: one([50, 80, 95]) }]) : plain;
            // Photos are often made much smaller. A half, a third or a quarter are common, too.
            const size = often(photo ? 75 : 40) && one([{ width: Math.max(1, w >> 1) }, { width: Math.ceil(w / between(2, 8)) }, { width: Math.ceil(w * between(8, 15) / 16) }, { width: 1 + some(w) }, { height: 1 + some(h) }]);
            return { ...example, source, options: { ...size, ...one([{ quality: one([90, 80, 50, 10]) }, { format: "jpeg", quality: one([100, 95, 90, 80, 50, 10]) }, { format: "baseline-jpeg", quality: one([100, 90, 80, 50]) }]) } };
        },
        async holds(example, engine) {
            const { frames, source: { kind, orientation, ...how }, options } = example, { pixels: drawn } = frames[0];
            let file = kind === "png" ? fileOf(example, plain, engine) : await sharp(Buffer.from(drawn.buffer, drawn.byteOffset, drawn.byteLength), { raw: { width: example.w, height: example.h, channels: 4 } }).removeAlpha()[kind](how).toBuffer();
            if (orientation) file = withOrientation(file, orientation);
            const result = engine.convert(file, options), { data, width: w, height: h } = result, jpeg = options.format?.includes("jpeg"), found = await other(data);
            // The same picture without losses, which other properties compare with other programs
            const pixels = kind === "png" && w === example.w && h === example.h ? drawn : readPng(engine.convert(file, { ...options, format: "png" }).data).frames[0].pixels;
            insist(found.length === pixels.length, `the result has ${found.length} pixels instead of ${pixels.length}`);
            // A file with fewer colors has rules of its own. They count what one sees, so the color of a faint pixel may change a lot. From a photo, the colors can be rounded in another way than in the PNG file.
            if (!jpeg && kind === "png" && !shown(result, { ...example, w, h }, options.format).frames[0].lossy) return fewerColors(seen(found), seen(pixels), w, options.quality);
            let off = 0, rough = 0, edge = 0;
            const over = (p, i) => { const a = p >>> 24; return jpeg ? ((p >>> 8 * i & 255) * a + 255 * (255 - a)) / 255 : p >>> 8 * i & 255; }, bright = p => 0.3 * over(p, 0) + 0.59 * over(p, 1) + 0.11 * over(p, 2);
            if (!jpeg) nearAlpha(found.map(p => p >>> 24), pixels, w);
            pixels.forEach((p, i) => {
                if (!jpeg && p >>> 24 === 0) return;
                off += Math.abs(bright(p) - bright(found[i] | 0xff000000));
                // A block mixes colors that are next to each other.
                for (const q of [i % w ? pixels[i - 1] : p, i < w ? p : pixels[i - w]]) { const by = Math.max(...[0, 1, 2].map(k => Math.abs(over(p, k) - over(q, k)))); rough += by, edge = Math.max(edge, by); }
            });
            const quality = options.quality ?? 90, most = (quality >= 80 ? 6 : quality >= 50 ? 12 : 30) + 0.5 * rough / pixels.length;
            // In the mean of a square or of the whole picture, errors to both sides are gone, and only a wrong color is left. This is only for photos without strong edges: there, noise is cut at black and white, and colors with half the size keep the light, which isn't the mean of the levels.
            const squares = new Map();
            pixels.forEach((p, i) => {
                if (!jpeg && p >>> 24 < 255) return;
                for (const at of [(i % w >> 4) + (Math.floor(i / w) >> 4) * w, -1]) {
                    const s = squares.get(at) ?? squares.set(at, [0, 0, 0, 0]).get(at);
                    for (let k = 0; k < 3; k++) s[k] += over(p, k) - over(found[i], k);
                    s[3]++;
                }
            });
            const far = quality >= 80 ? 3 : quality >= 50 ? 6 : 15;
            for (const [at, [r, g, b, n]] of squares) if (kind !== "png" && edge < 90 && n > 255) insist(Math.max(...[r, g, b].map(v => Math.abs(v / n))) < (at < 0 ? far : 3 * far), `the mean color ${at < 0 ? "" : `of the square (${at % w}, ${Math.floor(at / w)}) `}is off by ${[r, g, b].map(v => (v / n).toFixed(1))}`);
            insist(off / pixels.length < most, `the brightness is off by ${(off / pixels.length).toFixed(1)}, and ${most.toFixed(1)} would be much`);
        },
    },
    /** An animation with losses: each screen has exactly the alpha of the source and about its brightness, and another reader sees the same screens. */
    film: {
        weight: 8,
        make(random) {
            const { one, often, some, between } = random, half = often(8), example = half || often(45) ? jumping(random, half) : often(30) ? turning(random, 3000) : movie(random, often(10) ? 8000 : 1500), { w, h } = example;
            if (often(35)) {
                const film = (often(60) ? drifting : patterned)(random), simple = often(20);
                return { ...film, source: { kind: "gif", shared: often(75) }, options: { quality: simple ? between(90, 99) : between(90, 94), ...simple && { colors: "simple" }, ...one([{ width: film.w >> 1 }, { width: between(film.w >> 3, film.w >> 1) }, { width: between(film.w >> 2, film.w - 1) }]) } };
            }
            // Half the size of a GIF file has a way of its own.
            if (half) return { ...example, source: { ...sourceFor(random, true), kind: "gif" }, options: { quality: one([90, 80, 80, 50]), width: w >> 1 } };
            return { ...example, source: often(20) ? { kind: "lossy", quality: one([90, 60]) } : sourceFor(random, true), options: { quality: one([95, 90, 80, 50, 10]), ...often(35) && one([{ width: Math.max(1, w >> 1) }, { width: 1 + some(w) }, { height: 1 + some(h) }]) } };
        },
        async holds(example, engine) {
            const { options, source } = example, lossy = source.kind === "lossy" && engine.convert(fileOf(example, plain, engine), { quality: source.quality }), file = lossy ? Buffer.from(lossy.data) : fileOf(example, source, engine);
            const result = engine.convert(file, options), { data, width: w, height: h } = result, small = w < example.w || h < example.h;
            const { frames: stored } = shown(result, { ...example, w, h }, options.format);
            const ours = screensOf(shown(engine.convert(data, { format: "png" }), { ...example, w, h }, "png")), all = await other(data, false, true);
            insist(all.length === w * h * result.frames, "another reader finds all frames");
            const theirs = duringEach(all, stored, w * h);
            // Without losses, the same file shows what a smaller picture has to be. A file with losses is what another reader finds in it.
            const wanted = small ? screensOf(shown(engine.convert(file, { ...options, quality: 100, lossless: undefined }), { ...example, w, h }, "webp")) : lossy ? cut(duringEach(await other(file, false, true), shown(lossy, example, "webp").frames, w * h), w * h) : screensOf(example);
            if (source.kind !== "lossy") {
                const seen = means => nobodySees(stored, wanted, w, h, stepOf(options.quality), means);
                try { seen(false); } catch (error) {
                    if (source.kind !== "gif" || !mayBePlanes(options, small) || wanted.some(screen => screen.some(p => p < 0xff000000))) throw error;
                    // Many of these files stay pixels, such as those with few colors. Then they are the same as with "fine", and each pixel has to keep its own color.
                    if (Buffer.from(engine.convert(file, { ...options, colors: "fine" }).data).equals(Buffer.from(data))) throw error;
                    seen(true);
                }
                // As long as all frames have losses, a color stays where nothing changes close to it, and is there again if everything is as it was two frames before. A frame without losses doesn't mix colors, so it can change them.
                // Where several colors meet, both frames can lose something else of their edge: a change up to eight pixels away gives a block of colors other waves, and a frame that begins elsewhere has other blocks.
                for (let k = 1; k < stored.length && stored[k - 1].lossy && stored[k].lossy; k++) for (const last of k > 1 ? [k - 1, k - 2] : [0]) {
                    const near = changesNear(wanted[k], wanted[last], w, h, 4), [now, before] = [k, last].map(k => theirs.subarray(k * w * h, (k + 1) * w * h));
                    wanted[k].forEach((p, i) => {
                        if (near[i] || p < 0xff000000 || now[i] === before[i]) return;
                        const step = stepOf(options.quality), a = tintOf(now[i]), b = tintOf(before[i]), offs = a.map((v, c) => Math.abs(v - b[c])), most = 0.6 * step + 5;
                        if (offs.every(off => off <= most)) return;
                        const apart = apartNear(wanted[k], w, h, i, step < 30);
                        insist(offs.every((off, c) => off <= most + Math.min(0.3 * step, apart[c] / 4)), `the pixel (${i % w}, ${Math.floor(i / w)}) of frame ${k} is ${hex(now[i])}, but ${hex(before[i])} in frame ${last}, and nothing around it is different`);
                    });
                }
                wanted.forEach((screen, k) => noOldColors(theirs.subarray(k * w * h, (k + 1) * w * h), screen, w, h, stepOf(options.quality) / 2 + 14, k));
            }
            ours.forEach((screen, k) => {
                let off = 0, rough = 0;
                screen.forEach((p, i) => {
                    const q = theirs[k * w * h + i], s = wanted[k][i], place = `(${i % w}, ${Math.floor(i / w)}) of frame ${k}`;
                    insist(small ? Math.abs((p >>> 24) - (s >>> 24)) < 3 : p >>> 24 === s >>> 24, `alpha of the pixel ${place} is ${p >>> 24} instead of ${s >>> 24}`);
                    insist(p >>> 24 === q >>> 24 && (p < 0x1000000 || [0, 8, 16].every(b => Math.abs((p >>> b & 255) - (q >>> b & 255)) < 4)), `another reader sees ${hex(q)} instead of ${hex(p)} at the pixel ${place}`);
                    if (p < 0x1000000 || s < 0x1000000) return;
                    off += Math.abs(light(p) - light(s));
                    for (const n of [i % w ? wanted[k][i - 1] : s, i < w ? s : wanted[k][i - w]]) rough += Math.max(...[0, 8, 16].map(b => Math.abs((s >>> b & 255) - (n >>> b & 255))));
                });
                const most = (options.quality ?? 90) >= 80 ? 8 : 30;
                insist(off / screen.length < most + 0.5 * rough / screen.length, `the brightness of frame ${k} is off by ${(off / screen.length).toFixed(1)}`);
            });
        },
    },
    /** Few pixels change in a small picture whose neighbors have very different colors. Decoders mix these after a frame with losses, so the next frame has to paint more than the change, and never a part of 2 × 2 pixels that
     *  share a color. The definition of a right result counts for each screen (rule 2 in native/test/readers/loss.mjs). The films only compare colors where nothing changes nearby, and else the mean brightness. */
    touched: {
        weight: 3,
        make(random) {
            const { one, often, some, between } = random, w = between(6, 20), h = between(6, 20), slope = [some(12), some(12)], how = one(["random", "slope", "columns"]), grain = some(2 ** 30), rgb = (r, g, b) => 0xff000000 + r + (g << 8) + (b << 16);
            const pair = one([(d, f) => f ? rgb(d + 130, d, 230 - d) : rgb(d, d + 130, d + 120), (d, f) => f ? rgb(231, d, d + 32) : rgb(50, d + 100, d + 130), (d, f) => f ? rgb(25, d, d + 10) : rgb(d + 20, d + 32, 55), (d, f) => f ? rgb(29, 60 + d, 85 + d) : rgb(2 * d, 130, 57)]);
            const first = Uint32Array.from({ length: w * h }, (_, i) => { const x = i % w, y = Math.floor(i / w), n = Math.imul(i + grain, 2654435761) >>> 0; return how === "random" ? pair(n % 110, n >>> 20 & 1) : pair(how === "slope" ? (x * slope[0] + y * slope[1]) % 110 : n % 110, x & 1); });
            const frames = [first];
            for (let k = between(1, 3); k > 0; k--) {
                const pixels = frames.at(-1).slice(), line = often(30), across = line ? one([1, w]) : between(1, 3), down = line ? across === w ? 1 : h : between(1, 3), x0 = some(w - across + 1), y0 = some(h - down + 1), color = one([0xfff9f7f5, 0xff000000, rgb(248, 60 + some(80), 0)]);
                for (let y = y0; y < y0 + down; y++) pixels.fill(color, y * w + x0, y * w + x0 + across);
                frames.push(pixels);
            }
            return { w, h, frames: frames.map(pixels => ({ x: 0, y: 0, w, h, time: 20, gone: 0, blend: false, pixels })), plays: 0, source: one([{ kind: "png" }, { kind: "gif" }, { kind: "gif", shared: true }]), options: { quality: one([95, 90, 90, 85, 80]) } };
        },
        async holds(example, engine) {
            const { w, h, source, options, frames } = example, result = engine.convert(fileOf(example, source, engine), options), theirs = duringEach(await other(result.data, false, true), shown(result, example, options.format).frames, w * h);
            screensOf(example).forEach((screen, k) => {
                if (screen.some(p => p < 0xff000000)) return; // A smaller example can have transparent pixels.
                const values = Float64Array.from({ length: 3 * w * h }, (_, i) => theirs[k * w * h + Math.floor(i / 3)] >>> 8 * (i % 3) & 255), { need } = compareScreen({ w, h, pixels: Buffer.from(Uint32Array.from(screen).buffer) }, values, options.quality ?? 90);
                insist(need <= 1, `screen ${k} of ${frames.length} takes ${need.toFixed(2)} times what may be lost`);
            });
        },
    },
    /** Other pixels come and go on a picture of one color. In the end, all of it has this color again: nothing may keep the color that a frame with losses has mixed there.
     *  A color can stay as long as its mean is on the same level (see limits_of() in native/shrink.c), and the losses come to that. Those of single pixels are larger at a low quality. */
    leftover: {
        weight: 3,
        make(random) {
            const { one, some, between } = random, w = between(2, one([12, 12, 40])), h = between(2, one([12, 12, 30])), color = some(2 ** 24), count = between(3, 7), way = one(["back", "back", "fade"]), other = one([some(2 ** 24), color ^ some(2 ** 24) & 0x1f1f1f]);
            const spots = Array.from({ length: between(1, 9) }, () => some(w * h)), more = Array.from({ length: some(4) }, () => [some(w * h), some(2 ** 24)]), mixed = part => [0, 8, 16].reduce((sum, b) => sum + (Math.round((color >>> b & 255) * (1 - part) + (other >>> b & 255) * part) << b), 0);
            const frames = Array.from({ length: count }, (_, k) => {
                const pixels = new Uint32Array(w * h).fill(0xff000000 + (k ? color : 0));
                if (k && k < count - 1) for (const i of spots) pixels[i] = 0xff000000 + mixed(way === "back" ? 1 : 1 - (k - 1) / (count - 2));
                if (k && k < count - 1) for (const [i, p] of more.slice(0, k)) pixels[i] = 0xff000000 + p;
                return { x: 0, y: 0, w, h, time: 20, gone: 0, blend: false, pixels };
            });
            return { w, h, frames, plays: 0, source: one([{ kind: "png" }, { kind: "gif" }, { kind: "gif", shared: true, spare: 250 }]), options: { quality: one([95, 92, 90, 85, 80, 60]) } };
        },
        async holds(example, engine) {
            const { w, h, frames, source, options } = example, theirs = await other(engine.convert(fileOf(example, source, engine), options).data, false, true), step = stepOf(options.quality), wanted = frames.at(-1).pixels[0];
            // Smaller examples can end with other pictures.
            if (frames.at(-1).pixels.some(p => p !== wanted)) return;
            const most = 0.89 * (step <= 10 ? 4 : step <= 40 ? 8 : 16) + step / (step < 20 ? 4 : 2) + 1;
            theirs.subarray(-w * h).forEach((p, i) => {
                const off = Math.max(...video.slice(1).map(weight => Math.abs(weight.reduce((sum, v, b) => sum + v * ((p >>> 8 * b & 255) - (wanted >>> 8 * b & 255)), 0))));
                insist(off <= most, `the pixel (${i % w}, ${Math.floor(i / w)}) of the last frame is ${hex(p)}, but everything is ${hex(wanted)}`);
            });
        },
    },
};

/** The weights of red, green and blue in the brightness and both colors of a video, as video_color() in native/gif-reader.c has them */
const luma = [0.299, 0.587, 0.114], video = [luma.map(v => v * 219 / 255), ...[[2, 1.772], [0, 1.402]].map(([own, by]) => luma.map((v, i) => ((i === own) - v) / by * 224 / 255))];
const edgeAt = (edges, x, y, w) => { const { a, b, from, end, gray, mixed } = edges[(y >> 3) * (w >> 3) + (x >> 3)]; return (mixed ? Math.imul(mixed + 64 * (y & 7) + (x & 7), 2654435761) >>> 27 < 16 + from / 2 : (x & 7) * a + (y & 7) * b > from) ? end : gray; };

/** Whether something changed for each pixel or up to `most` pixels away */
function changesNear(now, before, w, h, most) {
    let near = Uint8Array.from(now, (p, i) => p !== before[i]);
    for (const [step, side, at] of [[1, w, i => i % w], [w, h, i => Math.floor(i / w)]]) {
        const last = near;
        near = last.slice();
        for (let i = 0; i < w * h; i++) if (last[i]) for (let d = Math.max(-most, -at(i)), end = Math.min(most, side - 1 - at(i)); d <= end; d++) near[i + d * step] = 1;
    }
    return near;
}

/** The step for waves of brightness in a lossy WebP file. vp8_tuning() in native/vp8/encoder.c chooses its number, and it is in RFC 6386, 14.1: one more for each number at first, then two.
 *  (After 83 it is three, but no quality here needs that.) Without a quality, it's 90, as for the module. Comparisons with something that isn't a number are always false, so a limit like that may never fail. */
export function stepOf(quality = 90) {
    if (!(quality > 0 && quality <= 100)) throw new TypeError(`no step for waves of brightness at quality ${quality}`);
    const q = quality / 100, place = Math.floor(127 * (1 - Math.cbrt(q < 0.75 ? q * 2 / 3 : 2 * q - 1))), number = place + (place < 9 ? 0 : place < 13 ? 1 : 2);
    return number < 55 ? number + 4 : 2 * number - 50;
}

/** Each opaque pixel has a color between those that are now up to three pixels away, up to `most` more for the losses. A decoder mixes the colors of neighbors. So a frame with a wrong edge, or one that forgets
 *  what a change reaches, shows a color that is gone. A change inside of a level doesn't reach others, see other_tints() in native/shrink.c: with 16 levels, that is up to 13 here. */
function noOldColors(shown, screen, w, h, most, k) {
    for (const weight of video.slice(1)) {
        const color = p => weight[0] * (p & 255) + weight[1] * (p >>> 8 & 255) + weight[2] * (p >>> 16 & 255);
        let low = Float64Array.from(screen, p => p < 0x1000000 ? Infinity : color(p)), high = low.map(v => v === Infinity ? -v : v);
        // The least and the most in seven columns, and then in seven rows
        for (const [step, side, at] of [[1, w, i => i % w], [w, h, i => Math.floor(i / w)]]) {
            const [a, b] = [low, high];
            low = a.slice(), high = b.slice();
            for (let i = 0; i < w * h; i++) for (let d = Math.max(-3, -at(i)), end = Math.min(3, side - 1 - at(i)); d <= end; d++) low[i] = Math.min(low[i], a[i + d * step]), high[i] = Math.max(high[i], b[i + d * step]);
        }
        screen.forEach((p, i) => {
            if (p < 0xff000000) return;
            const v = color(shown[i]);
            insist(v >= low[i] - most && v <= high[i] + most, `the pixel (${i % w}, ${Math.floor(i / w)}) of frame ${k} is ${hex(shown[i])} instead of ${hex(p)}, and nothing around it has such a color`);
        });
    }
}

/** What a frame of a lossy animation leaves out looks like what has been there since a frame painted it. A quarter of the step for waves may be missing in the brightness and in both colors of a pixel,
 *  and half as much in the means of 2 × 2 pixels (slack_of() in native/slack.h). Four pixels in a row may be a third of it too bright together, and so may two above each other: otherwise,
 *  two rows that change in opposite directions would stay as a line. With `means`, only these have colors: they show the one that they had
 *  when a frame painted them. The first frames of such a file can be pixels, and paint only some of the four. Then it's the mean of what the screen shows.
 *  Planes compare whole numbers, but not those of the wanted colors. Each of their values comes from the source: it's rounded by up to 1/2, and before that the words of video_color() are, by up to 1/32 for the
 *  brightness and 1/8 for a color. The wanted picture rounds red, green and blue by up to 1/2 of each, and their weights are 219 / 255 and 224 / 255 together. Another 1/32 is for the sums that gif-planes.c makes
 *  shorter between rows and columns, and for its own weights of rows: both were about 0.013 at most in 13,353 films with planes. The old and the new value can be off in opposite directions, so all of it counts twice. */
function nobodySees(stored, wanted, w, h, step, means) {
    const light = 2 * (1 / 2 + 1 / 32 + 219 / 510 + 1 / 32), tint = 2 * (1 / 2 + 1 / 8 + 224 / 510 + 1 / 32);
    const [most, mostOfFour, mostOfColor] = means ? [Math.floor(step / 4) + light, Math.floor(step / 2) / 4 + light, Math.floor(step / 8) + tint] : [step / 4 + 1.5, step / 8 + 1.5];
    const mostOfSome = n => Math.floor(step / 3) / n + (means ? light : 1.5);
    const last = wanted[0].slice(), offs = (now, old) => video.map(weight => weight.reduce((sum, v, b) => sum + v * ((now >>> 8 * b & 255) - (old >>> 8 * b & 255)), 0));
    const near = (now, old) => now === old || Math.max(now, old) < 0x1000000 || now >>> 24 === old >>> 24 && offs(now, old).every((off, c) => c && means || Math.abs(off) <= most);
    // A painted pixel gets its new color, or the one before if nobody sees a difference. So there can be several colors of which each may be there.
    const others = new Map(), at2 = i => (Math.floor(i / w) >> 1) * (w + 1 >> 1) + (i % w >> 1), tints = means ? wanted.map(screen => tintsOf(screen, w, h)) : [], groups = means ? Array.from({ length: tints[0].length / 2 }, (_, g) => [tints[0].slice(2 * g, 2 * g + 2)]) : [];
    for (let k = 1; k < wanted.length; k++) {
        const { x, y, w: across, h: down, blend, lossy, alpha, pixels } = stored[k], sums = new Float64Array(3 * (w + 1 >> 1)), row4 = new Float64Array(w >> 2), column2 = new Float64Array(w), shows = means && last.slice(), fresh = new Uint8Array(groups.length);
        for (let i = 0; i < w * h; i++) {
            const column = i % w, row = Math.floor(i / w), now = wanted[k][i], old = last[i];
            if (means || now !== old || others.has(i)) {
                const at = (row - y) * across + column - x, inside = column >= x && column < x + across && row >= y && row < y + down;
                const painted = inside && (!blend || (lossy ? alpha?.[at] ?? 255 : pixels[at] >>> 24)), may = [old, ...others.get(i) ?? []].filter(p => near(now, p));
                insist(painted || may.length, `the pixel (${column}, ${row}) of frame ${k} stays ${hex(old)} instead of ${hex(now)}`);
                if (means && painted) shows[i] = now, fresh[at2(i)] = 1;
                if (painted && !may.includes(now)) may.unshift(now);
                last[i] = may.shift();
                // Where more than one color may be there, nobody knows the sum.
                const change = may.length ? NaN : painted || Math.max(now, old) < 0x1000000 ? 0 : offs(now, last[i])[0];
                if (column >> 2 < row4.length) row4[column >> 2] += change;
                column2[column] += change;
                if (may.length) others.set(i, may); else others.delete(i);
                if (!painted && !may.length && Math.max(now, old) >= 0x1000000) offs(now, last[i]).forEach((off, c) => { if (!c || !means) sums[3 * (column >> 1) + c] += off; });
            }
            if (column === w - 1) {
                row4.forEach((sum, j) => insist(!(Math.abs(sum) / 4 > mostOfSome(4)), `the mean of 4 × 1 pixels at (${4 * j}, ${row}) of frame ${k} has changed by ${(sum / 4).toFixed(1)}`));
                row4.fill(0);
                if (row & 1) column2.forEach((sum, j) => insist(!(Math.abs(sum) / 2 > mostOfSome(2)), `the mean of 1 × 2 pixels at (${j}, ${row - 1}) of frame ${k} has changed by ${(sum / 2).toFixed(1)}`));
                if (row & 1) column2.fill(0);
            }
            if (column === w - 1 && (row & 1 || row === h - 1)) {
                // At an odd side, the last pixels count twice.
                const times = c => (row & 1 ? 1 : 2) * (w & 1 && c === w >> 1 ? 2 : 1);
                sums.forEach((sum, j) => insist(Math.abs(sum) * times(Math.floor(j / 3)) / 4 <= mostOfFour, `the mean of 2 × 2 pixels at (${2 * Math.floor(j / 3)}, ${row & ~1}) of frame ${k} has changed by ${(sum / 4).toFixed(1)}`));
                sums.fill(0);
            }
        }
        if (!means) continue;
        // Which colors can each group have on the screen, and is one of them close enough to the right one?
        const mixed = tintsOf(shows, w, h);
        groups.forEach((colors, g) => {
            if (fresh[g]) colors.unshift(mixed.slice(2 * g, 2 * g + 2));
            groups[g] = colors.filter(color => color.every((v, c) => Math.abs(v - tints[k][2 * g + c]) <= mostOfColor));
            const across = w + 1 >> 1;
            insist(groups[g].length, `the color of the 2 × 2 pixels at (${2 * (g % across)}, ${2 * Math.floor(g / across)}) of frame ${k} stays ${colors.at(-1).map(v => v.toFixed(1)).join(", ")} instead of ${[...tints[k].slice(2 * g, 2 * g + 2)].map(v => v.toFixed(1)).join(", ")}`);
        });
    }
}

/** Both colors of each 2 × 2 pixels */
function tintsOf(screen, w, h) {
    const across = w + 1 >> 1, sums = new Float64Array(2 * across * (h + 1 >> 1)), count = new Uint8Array(sums.length >> 1);
    screen.forEach((p, i) => { const g = (Math.floor(i / w) >> 1) * across + (i % w >> 1); count[g]++, video.slice(1).forEach((weight, c) => { sums[2 * g + c] += weight.reduce((sum, v, b) => sum + v * (p >>> 8 * b & 255), 0); }); });
    return sums.map((sum, i) => sum / count[i >> 1]);
}

/** Both colors of a pixel */
const tintOf = p => video.slice(1).map(weight => weight.reduce((sum, v, b) => sum + v * (p >>> 8 * b & 255), 0));
/** How far these are apart among the pixels up to eight away: a block of colors is so large, and loses its waves as a whole. With `strict`, it's 0 if some pixels up to four away are
 *  transparent: their colors are borrowed, and have to stay as well.
 *  A mistake with them happens at any quality, but it's usually no more than a quarter of the color. Only the small losses from quality 80 on leave that visible, so only these are strict. */
function apartNear(screen, w, h, i, strict) {
    const x = i % w, y = Math.floor(i / w), found = [];
    for (let b = Math.max(0, y - 8); b <= Math.min(h - 1, y + 8); b++) for (let a = Math.max(0, x - 8); a <= Math.min(w - 1, x + 8); a++) {
        const p = screen[b * w + a];
        if (p >= 0x1000000) found.push(tintOf(p));
        else if (strict && Math.abs(a - x) < 5 && Math.abs(b - y) < 5) return [0, 0];
    }
    return [0, 1].map(c => Math.max(...found.map(v => v[c])) - Math.min(...found.map(v => v[c])));
}

/** The file of a picture whose example only says how it is made */
/** Whether a file has fewer samples for colors. Then programs put some of their own between them. */
const hasHalf = how => !keepsAll(how) && (how.kind !== "jpeg" || how.chromaSubsampling !== "4:4:4" && !how.gray);
/** The package has a limit for a file, see src/engine/input.mjs. */
const tooLarge = file => file.length > 2 ** 23;
function shotFile({ w, h, source: { look, number, clear, ...how } }) { return writtenBy(shot(ownChance(number, 0), look, w, h, clear), how); }

/** Two readers of a file with losses see the same: each sample is less than 4 away. If colors have fewer samples (`half`), programs put something of their own between them. Then
 *  the brightness of each pixel counts, unless a color is at its limit, and the `mean` of all colors in squares of 16 × 16. */
export function close(found, wanted, w, half, what = "the picture", faint = 0, mean = 3) {
    insist(found.length === wanted.length, `${what} has another size`);
    const h = wanted.length / w, across = Math.ceil(w / 16), sums = half && new Float64Array(3 * across * Math.ceil(h / 16)), counts = half && new Uint16Array(sums.length / 3);
    for (let i = 0; i < wanted.length; i++) {
        const p = found[i], q = wanted[i];
        if (p === q) { if (half) counts[(Math.floor(i / w) >> 4) * across + (i % w >> 4)]++; continue; }
        if (Math.abs((p >>> 24) - (q >>> 24)) > faint) insist(false, `${what}: alpha of the pixel (${i % w}, ${Math.floor(i / w)}) is ${p >>> 24} instead of ${q >>> 24}`);
        if (q < 0x1000000) continue;
        // Each step of rounding counts more for the color of a faint pixel.
        const most = faint ? Math.max(4, 1020 / (q >>> 24)) : 4;
        const r = (p & 255) - (q & 255), g = (p >>> 8 & 255) - (q >>> 8 & 255), b = (p >>> 16 & 255) - (q >>> 16 & 255);
        if (half) {
            const square = (Math.floor(i / w) >> 4) * across + (i % w >> 4), limits = v => v === 0 || v === 255;
            counts[square]++, sums[3 * square] += r, sums[3 * square + 1] += g, sums[3 * square + 2] += b;
            if (Math.abs(0.299 * r + 0.587 * g + 0.114 * b) >= most && ![p, q].some(v => limits(v & 255) || limits(v >>> 8 & 255) || limits(v >>> 16 & 255))) insist(false, `${what}: the pixel (${i % w}, ${Math.floor(i / w)}) is ${hex(p)} instead of ${hex(q)}`);
        } else if (Math.max(Math.abs(r), Math.abs(g), Math.abs(b)) >= most) insist(false, `${what}: the pixel (${i % w}, ${Math.floor(i / w)}) is ${hex(p)} instead of ${hex(q)}`);
    }
    if (half) sums.forEach((sum, i) => { const n = counts[Math.floor(i / 3)]; if (n > 100 && Math.abs(sum) / n >= mean) insist(false, `${what}: channel ${i % 3} of the square (${16 * (Math.floor(i / 3) % across)}, ${16 * Math.floor(Math.floor(i / 3) / across)}) is ${(sum / n).toFixed(1)} away`); });
}

const cut = (all, size) => Array.from({ length: all.length / size }, (_, i) => all.subarray(i * size, (i + 1) * size));
/** Making the levels of a large picture takes long, so there is only one for each choice of factors. */
const largeLevels = {};
const light = p => 0.3 * (p & 255) + 0.59 * (p >>> 8 & 255) + 0.11 * (p >>> 16 & 255);

/** Whether the scans of a progressive JPEG file have all bits of all levels */
function isComplete(file, count) {
    const done = new Set();
    for (let at = 2; ;) {
        while (file[at + 1] === 255) at++; // bytes that only fill
        if (file[at + 1] === 0xd9) return done.size === 64 * count;
        let end = at + 2 + file.readUInt16BE(at + 2);
        if (file[at + 1] === 0xda) {
            const n = file[at + 4], [first, last, bits] = file.subarray(at + 5 + 2 * n);
            for (let i = 0; i < n && !(bits & 15); i++) for (let k = first; k <= last; k++) done.add(256 * file[at + 5 + 2 * i] + k);
            while (file[end] !== 255 || file[end + 1] === 0 || (file[end + 1] & 0xf8) === 0xd0) end++;
        }
        at = end;
    }
}

/** The pixels that sharp finds, or nothing if it doesn't know such a file */
async function other(data, may, animated = false) {
    try {
        const all = await sharp(withoutProfile(Buffer.from(data.buffer, data.byteOffset, data.length)), { failOn: "warning", animated }).toColourspace("srgb").ensureAlpha().raw().toBuffer();
        return new Uint32Array(all.buffer.slice(all.byteOffset, all.byteOffset + all.length));
    } catch (error) {
        if (may) return;
        throw new Error(`sharp: ${error.message}`);
    }
}
/** Our reader and sharp see the same, up to `most`. For levels that no picture has, ours can be 3 away from the exact sample, and libjpeg 2.2 (see native/test/readers/jpeg.mjs). With `half`, colors have fewer samples than brightness. Programs put something of their own between them, so only the brightness counts. */
async function alike(file, options, engine, half, may, most = 4, orientation = 1) {
    // sharp also turns a picture if the orientation has another type than EXIF says, so this does it here.
    const shown = await other(file, may), { frames: [{ pixels, w }] } = readPng(engine.convert(file, options).data);
    if (!shown) return;
    const { pixels: theirs } = turned({ w: orientation > 4 ? shown.length / w : w, h: orientation > 4 ? w : shown.length / w, pixels: shown }, orientation);
    insist(theirs.length === pixels.length, "the picture has another size");
    pixels.forEach((p, i) => {
        const q = theirs[i], [a, b] = [p, q].map(v => [v & 255, v >>> 8 & 255, v >>> 16 & 255]), bright = ([r, g, b]) => 0.299 * r + 0.587 * g + 0.114 * b;
        insist(p >>> 24 === q >>> 24, `alpha of the pixel (${i % w}, ${Math.floor(i / w)}) is ${p >>> 24} instead of ${q >>> 24}`);
        if (q < 0x1000000 || half && [...a, ...b].some(v => v === 0 || v === 255)) return;
        insist(half ? Math.abs(bright(a) - bright(b)) < most : a.every((v, k) => Math.abs(v - b[k]) < most), `the pixel (${i % w}, ${Math.floor(i / w)}) is ${hex(p)} instead of ${hex(q)}`);
    });
}
/** A TIFF file whose strips or tiles are JPEG files shows what sharp finds in each of these. */
/** A JPEG file with an orientation. It goes behind the first two bytes. */
function withOrientation(data, orientation, exif = {}) {
    const tags = Buffer.concat([Buffer.from("Exif\0\0"), exifOf(orientation, exif)]), size = Buffer.alloc(2);
    size.writeUInt16BE(tags.length + 2);
    return Buffer.concat([data.subarray(0, 2), Buffer.of(255, 0xe1), size, tags, data.subarray(2)]);
}
async function alikeTiff({ w, h, pixels, rows, tiled, how }, options, engine) {
    const wide = tiled ?? w, tall = tiled ? 16 * Math.ceil(rows / 16) : rows, photos = [], wanted = new Uint32Array(w * h);
    for (let top = 0; top < h; top += tall) for (let left = 0; left < w; left += wide) {
        const high = tiled ? tall : Math.min(tall, h - top), part = Uint32Array.from({ length: wide * high }, (_, i) => pixels[Math.min(h - 1, top + Math.floor(i / wide)) * w + Math.min(w - 1, left + i % wide)]);
        photos.push(await sharp(Buffer.from(part.buffer), { raw: { width: wide, height: high, channels: 4 } }).removeAlpha().jpeg(how).toBuffer());
        (await other(photos.at(-1))).forEach((p, i) => { const x = left + i % wide, y = top + Math.floor(i / wide); if (x < w && y < h) wanted[y * w + x] = p; });
    }
    const opaque = pixels.map(p => (p | 0xff000000) >>> 0), file = tiffFile({ w, h, frames: [{ pixels: opaque }] }, { rows, tiled, photos }), found = readPng(engine.convert(file, options).data).frames[0].pixels;
    found.forEach((p, i) => insist([0, 8, 16].every(b => Math.abs((p >>> b & 255) - (wanted[i] >>> b & 255)) < 4), `the pixel (${i % w}, ${Math.floor(i / w)}) of a TIFF file with JPEG data is ${hex(p)} instead of ${hex(wanted[i])}`));
}

sharp.concurrency(1), sharp.cache(false);
