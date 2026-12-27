// What has to be true for each picture, file and choice of options. A property has make(random), which gives an example, and holds(example, engine), which throws if it isn't
// true for it. An example is { w, h, frames, plays, source, options }: a movie, or a picture with a single frame, how its file is made, and what is asked for.
// An example says everything, so that shrink.mjs can make it smaller, and a test can repeat it.
import sharp from "sharp";
import { randomFile, random as jpegChance } from "../../native/test/readers/writers/jpeg.mjs";
import { filled, frame, random as vp8Chance, randomFrame, webp, write } from "../../native/test/readers/writers/vp8.mjs";
import { fileOf, hasProfile, orientationOf, plainOf, profileOf, sourceFor } from "./files.mjs";
import { placeIn, picture, seen, sizeFor, turned } from "./pictures.mjs";
import { readPng, screensOf } from "./png.mjs";
import { insist, readWebp } from "./webp.mjs";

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
function movie(random, most = 1500) {
    const { some, one, often, between } = random, simple = often(60), [w, h] = sizeFor(random, most), count = between(2, 6), opaque = often(40);
    const own = (size, more = {}) => picture(random, { size, simple, opaque, ...more }), frames = [];
    for (let k = 0; k < count; k++) {
        const last = frames.findLast(f => f.w === w && f.h === h), kind = k ? some(10) : 0, time = 10 * between(2, 60), rest = { time, gone: one([0, 0, 0, 1, 2]), blend: simple && often(50) };
        if (kind < 2 || !last) frames.push({ x: 0, y: 0, ...own([w, h]), ...rest });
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

/** The screens of a result, and its description */
function shown(result, { w, h, frames, plays }, format) {
    const found = read(result.data, format);
    insist(found.w === w && found.h === h && result.width === w && result.height === h, `the result has ${found.w} × ${found.h} pixels, and says ${result.width} × ${result.height}`);
    insist(found.frames.length === frames.length && result.frames === frames.length, `the result has ${found.frames.length} frames, and says ${result.frames}`);
    if (frames.length > 1) {
        insist(found.plays === (plays ?? 0), `the result plays ${found.plays} times`);
        found.frames.forEach((f, i) => insist(Math.abs(f.time - frames[i].time) < 1e-6, `frame ${i} takes ${f.time} ms instead of ${frames[i].time}`));
    }
    return found;
}

export const properties = {
    /** A picture without losses is exactly the same, from any file, and the file keeps all rules. Also with a lower quality, if the file has no losses. */
    exact: {
        weight: 10,
        make(random) {
            const { one, often, some } = random, example = still(random, picture(random, often(1) ? { most: 5e5, kind: one(["walk", "walk", "runs", "flat", "mixed", "photo"]) } : { most: often(4) ? 40000 : often(30) ? 6000 : 1200 }));
            return { ...example, options: { ...one([{ quality: 100 }, { quality: 100 }, { quality: 100 }, { format: "png" }, { quality: one([90, 80, 60, 1 + some(99)]) }]), ...often(8) && { careful: 1 } } };
        },
        holds(example, engine) {
            const { source, options } = example, { w, h, pixels } = turned({ ...example, pixels: example.frames[0].pixels }, orientationOf(source));
            const found = shown(engine.convert(fileOf(example, source, engine), options), { ...example, w, h }, options.format), [picture] = found.frames;
            if (hasProfile(source, example.frames[0].pixels) && !options.format?.includes("jpeg")) insist(found.profile && profileOf(source.profile).equals(found.profile), "the color profile stays");
            if (!picture.lossy) same(seen(picture.pixels), seen(pixels), w, "without losses");
            else {
                insist(!isExact(options), "the best quality has no losses");
                // Alpha never has losses.
                same(picture.alpha ?? new Uint8Array(pixels.length).fill(255), Uint8Array.from(pixels, p => p >>> 24), w, "alpha");
            }
        },
    },
    /** The same for an animation: each screen is the same, with the same times. */
    moving: {
        weight: 4,
        make(random) {
            const example = movie(random, random.often(5) ? 8000 : 900);
            return { ...example, source: sourceFor(random, true), options: random.one([{ quality: 100 }, { quality: 100 }, { format: "png" }]) };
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
            const file = fileOf(example, example.source, engine), [a, b] = [{ quality: 100 }, { format: "png" }].map(o => engine.convert(file, { ...o, ...example.options })), size = { w: b.width, h: b.height, frames: example.frames };
            const [one, two] = [shown(a, size, "webp"), shown(b, size, "png")];
            same(seen(one.frames[0].pixels), seen(two.frames[0].pixels), b.width, "WebP and PNG");
            // A picture with a single color keeps it.
            const [first] = example.frames[0].pixels;
            if (example.frames[0].pixels.every(p => p === first)) insist(seen(two.frames[0].pixels).every(p => p === (first < 0x1000000 ? 0 : first)), `a single color ${hex(first)} becomes ${hex(two.frames[0].pixels[0])}`);
        },
    },
    /** Files with losses from other writers, as another reader sees them. Alpha is exact, and a color may be rounded in another way. */
    photos: {
        weight: 2,
        make(random) {
            const { one, often, some } = random, example = still(random, picture(random, { most: 2500, kind: often(40) ? one(["photo", "walk"]) : undefined })), quality = one([1, 20, 50, 75, 90, 95, 100]);
            const source = one([() => ({ kind: "webp", quality, effort: some(5), alphaQuality: one([100, 50]), preset: one(["default", "photo", "drawing", "text"]) }),
                () => ({ kind: "jpeg", quality, chromaSubsampling: one(["4:4:4", "4:4:4", "4:2:0"]), progressive: often(50), mozjpeg: often(20), gray: often(20) })])();
            return { ...example, source, options: { format: "png" } };
        },
        async holds({ w, h, frames: [{ pixels }], source: { kind, gray, ...how }, options }, engine) {
            let file = sharp(Buffer.from(pixels.buffer, pixels.byteOffset, pixels.byteLength), { raw: { width: w, height: h, channels: 4 } });
            if (kind === "jpeg") file = file.removeAlpha();
            if (gray) file = file.toColourspace("b-w");
            await alike(await file[kind](how).toBuffer(), options, engine, kind === "jpeg" && how.chromaSubsampling !== "4:4:4" && !gray);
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
    /** A result with losses is still the same picture, and another reader takes it without a complaint. */
    lossy: {
        weight: 2,
        make(random) {
            const { one, often } = random, example = still(random, picture(random, { most: 2500, kind: often(50) ? one(["photo", "walk", "gradient", "flat"]) : undefined }));
            return { ...example, source: plain, options: one([{ quality: one([90, 80, 50, 10]) }, { format: "jpeg", quality: one([100, 95, 90, 80, 50, 10]) }, { format: "baseline-jpeg", quality: one([100, 90, 80, 50]) }]) };
        },
        async holds(example, engine) {
            const { w, frames: [{ pixels }], options } = example, { data } = engine.convert(fileOf(example, plain, engine), options), jpeg = options.format?.includes("jpeg"), found = await other(data);
            let off = 0, rough = 0;
            const over = (p, i) => { const a = p >>> 24; return jpeg ? ((p >>> 8 * i & 255) * a + 255 * (255 - a)) / 255 : p >>> 8 * i & 255; }, bright = p => 0.3 * over(p, 0) + 0.59 * over(p, 1) + 0.11 * over(p, 2);
            pixels.forEach((p, i) => {
                if (!jpeg) insist(p >>> 24 === found[i] >>> 24, `alpha of the pixel (${i % w}, ${Math.floor(i / w)}) is ${found[i] >>> 24} instead of ${p >>> 24}`);
                if (!jpeg && p >>> 24 === 0) return;
                off += Math.abs(bright(p) - bright(found[i] | 0xff000000));
                // A block mixes colors that are next to each other.
                for (const q of [i % w ? pixels[i - 1] : p, i < w ? p : pixels[i - w]]) rough += Math.max(...[0, 1, 2].map(k => Math.abs(over(p, k) - over(q, k))));
            });
            const quality = options.quality ?? 90, most = (quality >= 80 ? 6 : quality >= 50 ? 12 : 30) + 0.5 * rough / pixels.length;
            insist(off / pixels.length < most, `the brightness is off by ${(off / pixels.length).toFixed(1)}, and ${most.toFixed(1)} would be much`);
        },
    },
    /** An animation with losses: each screen has exactly the alpha of the source and about its brightness, and another reader sees the same screens. */
    film: {
        weight: 2,
        make(random) {
            const { one, often } = random, example = movie(random, often(10) ? 8000 : 1500);
            return { ...example, source: sourceFor(random, true), options: { quality: one([95, 90, 80, 50, 10]) } };
        },
        async holds(example, engine) {
            const { w, h, options, frames } = example, { data } = engine.convert(fileOf(example, example.source, engine), options), result = { data, width: w, height: h, frames: frames.length };
            shown(result, example, options.format);
            const ours = screensOf(readPng(engine.convert(data, { format: "png" }).data)), theirs = await other(data, false, true), wanted = screensOf(example);
            insist(theirs.length === w * h * frames.length && ours.length === frames.length, "another reader finds all frames");
            ours.forEach((screen, k) => {
                let off = 0, rough = 0;
                screen.forEach((p, i) => {
                    const q = theirs[k * w * h + i], s = wanted[k][i], place = `(${i % w}, ${Math.floor(i / w)}) of frame ${k}`;
                    insist(p >>> 24 === s >>> 24, `alpha of the pixel ${place} is ${p >>> 24} instead of ${s >>> 24}`);
                    insist(p >>> 24 === q >>> 24 && (p < 0x1000000 || [0, 8, 16].every(b => Math.abs((p >>> b & 255) - (q >>> b & 255)) < 4)), `another reader sees ${hex(q)} instead of ${hex(p)} at the pixel ${place}`);
                    if (p < 0x1000000) return;
                    off += Math.abs(light(p) - light(s));
                    for (const n of [i % w ? wanted[k][i - 1] : s, i < w ? s : wanted[k][i - w]]) rough += Math.max(...[0, 8, 16].map(b => Math.abs((s >>> b & 255) - (n >>> b & 255))));
                });
                const most = (options.quality ?? 90) >= 80 ? 8 : 30;
                insist(off / screen.length < most + 0.5 * rough / screen.length, `the brightness of frame ${k} is off by ${(off / screen.length).toFixed(1)}`);
            });
        },
    },
};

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
        const all = await sharp(data, { failOn: "warning", animated }).toColourspace("srgb").ensureAlpha().raw().toBuffer();
        return new Uint32Array(all.buffer.slice(all.byteOffset, all.byteOffset + all.length));
    } catch (error) {
        if (may) return;
        throw new Error(`sharp: ${error.message}`);
    }
}
/** Our reader and sharp see the same, up to `most`. For levels that no picture has, ours can be 3 away from the exact sample, and libjpeg 2.2 (see native/test/readers/jpeg.mjs). With `half`, colors have fewer samples than brightness. Programs put something of their own between them, so only the brightness counts. */
async function alike(file, options, engine, half, may, most = 4) {
    const theirs = await other(file, may), { frames: [{ pixels, w }] } = readPng(engine.convert(file, options).data);
    if (!theirs) return;
    insist(theirs.length === pixels.length, "the picture has another size");
    pixels.forEach((p, i) => {
        const q = theirs[i], [a, b] = [p, q].map(v => [v & 255, v >>> 8 & 255, v >>> 16 & 255]), bright = ([r, g, b]) => 0.299 * r + 0.587 * g + 0.114 * b;
        insist(p >>> 24 === q >>> 24, `alpha of the pixel (${i % w}, ${Math.floor(i / w)}) is ${p >>> 24} instead of ${q >>> 24}`);
        if (q < 0x1000000 || half && [...a, ...b].some(v => v === 0 || v === 255)) return;
        insist(half ? Math.abs(bright(a) - bright(b)) < most : a.every((v, k) => Math.abs(v - b[k]) < most), `the pixel (${i % w}, ${Math.floor(i / w)}) is ${hex(p)} instead of ${hex(q)}`);
    });
}
sharp.concurrency(1), sharp.cache(false);
