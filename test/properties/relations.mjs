// Sentences about two or more results of the same ordinary picture. Nobody has to know the right result for them: a picture turned upside down needs about as many
// bytes, more effort makes no PNG file larger, and a file that is converted again stays about the same. An example only has the numbers of its picture (see
// ordinary.mjs), so it is short, but nothing makes it smaller. The limits are wider than what 30,000 examples needed on 2026-12-29, unless a comment says more.
import sharp from "sharp";
import { fileOf } from "./files.mjs";
import { ordinary } from "./ordinary.mjs";
import { turned } from "./pictures.mjs";
import { fileOfPixels, formFor, kindOfFile, likeness, ordinaryFile, wishFor } from "./sources.mjs";
import { readPng, screensOf } from "./png.mjs";
import { insist, readWebp } from "./webp.mjs";

/** An example with an ordinary picture. `most` pixels keep the short tests short. */
function chosen(random, options, { most = 60000, ...how } = {}) {
    const numbers = ordinary(random, { most, ...how }), wish = wishFor(random, numbers);
    return { w: numbers.w, h: numbers.h, frames: [], source: { kind: "ordinary", numbers, form: formFor(random, numbers) }, options: { ...wish, ...options?.(wish, numbers) } };
}
const fileFor = ({ source: { numbers, form } }) => ordinaryFile(numbers, form);
const sizeOf = ({ width, height }) => ({ ...width && { width }, ...height && { height } });
/** The pixels of a still result, where all transparent ones are the same */
async function pixelsOf(data) {
    const { data: d, info } = await sharp(data).toColourspace("srgb").ensureAlpha().raw().toBuffer({ resolveWithObject: true });
    return { w: info.width, h: info.height, pixels: new Uint32Array(d.buffer.slice(d.byteOffset, d.byteOffset + d.length)).map(p => p < 0x1000000 ? 0 : p) };
}
function same(a, b, what, levels = 0) {
    insist(a.w === b.w && a.h === b.h, `${what}: ${a.w} × ${a.h} pixels instead of ${b.w} × ${b.h}`);
    const at = a.pixels.findIndex((p, i) => p !== b.pixels[i] && !(levels && [0, 8, 16, 24].every(k => Math.abs((p >>> k & 255) - (b.pixels[i] >>> k & 255)) * (k < 24 ? p >>> 24 : 255) <= 255 * levels)));
    insist(at < 0, `${what}: the pixel (${at % a.w}, ${Math.floor(at / a.w)}) is ${a.pixels[at]?.toString(16)} instead of ${b.pixels[at]?.toString(16)}`);
}

export const relations = {
    /** A smaller photo has the same pixels if its source is turned, whether they are turned in the file or it only says so in its orientation, and its files are about as large. Only photos with some noise:
     *  others are reduced with another filter if three of four neighbors are equal, and that is counted at some places only. Turned, a picture close to this limit can get the other filter. */
    upside: {
        weight: 0.2,
        make(random) {
            const example = chosen(random, undefined, { kind: "photo" }), { numbers } = example.source;
            numbers.knobs[1] = Math.max(0.5, numbers.knobs[1]);
            example.source.turn = random.between(2, 8);
            return example;
        },
        async holds(example, engine) {
            const { movie } = await fileFor(example), { turn } = example.source, { width, height, ...rest } = example.options, picture = { w: movie.w, h: movie.h, pixels: movie.frames[0].pixels }, other = turned(picture, turn);
            const there = { ...rest, ...sizeOf(turn > 4 ? { width: height, height: width } : { width, height }) }, one = { ...movie, frames: [{ x: 0, y: 0, ...picture }] };
            const files = [[fileOf(one, { kind: "png" }, engine), example.options], [fileOf({ ...one, w: other.w, h: other.h, frames: [{ x: 0, y: 0, ...other }] }, { kind: "png" }, engine), there], [fileOf(one, { kind: "png", orientation: turn }, engine), there]];
            const [x, y, z] = await Promise.all(files.map(([file, options]) => pixelsOf(engine.convert(file, { ...sizeOf(options), format: "png" }).data)));
            // Rows and columns are rounded one after the other, so that both orders differ by a level.
            same(y, turned(x, turn), `turned (${turn})`, turn > 4 ? 2 : 0), same(z, y, `with the orientation ${turn}`, turn > 4 ? 2 : 0);
            const [p, q, r] = files.map(([file, options]) => engine.convert(file, options).data.length);
            insist(Math.max(p, q, r) < 1.2 * Math.min(p, q, r) + 200, `turned (${turn}), a file has ${q} instead of ${p} bytes, and ${r} with the orientation`);
        },
    },
    /** An interlaced PNG file gives the same smaller picture as another one, also right after another conversion in the same memory. Drawings have many equal rows, and the filters only compute
     *  those once. Files with a side above 512 pixels are made smaller row by row while they are read, but interlaced ones only at the end. */
    laced: {
        weight: 0.2,
        make(random) {
            const { between, often, one } = random, example = chosen(random, undefined, { most: 4e5, kind: one(["chart", "chart", "screen", "text", "icon", "gradient", "pixels", "photo"]) }), { numbers } = example.source;
            // One side is above the limit, mostly.
            if (often(80)) { const long = between(513, 1100), short = between(40, 400), wide = often(50); [example.w, example.h] = [numbers.w, numbers.h] = wide ? [long, short] : [short, long]; }
            const width = Math.max(1, Math.round(numbers.w * between(20, 95) / 100));
            return { ...example, source: { ...example.source, form: { as: "png", palette: often(30) }, line: often(50) ? one([1, 1, 2, 3]) : 0 }, options: { format: "png", width } };
        },
        async holds(example, engine) {
            const { movie } = await fileFor(example), { form, line } = example.source;
            // A border at the top: these rows are unlike all others.
            movie.frames[0].pixels.fill(0xff804020, 0, line * movie.w);
            // One after the other: with a palette, libimagequant begins with rand() of the whole process, so two at a time can get other colors.
            const files = [];
            for (const progressive of [false, true]) files.push(await fileOfPixels(movie, { ...form, progressive }));
            // The second time, the memory has what the first one left there.
            const [plain, laced, again] = [files[0], files[1], files[1]].map(file => engine.convert(file, example.options).data), wanted = await pixelsOf(plain);
            same(await pixelsOf(laced), wanted, "interlaced"), same(await pixelsOf(again), wanted, "interlaced, for the second time");
        },
    },
    /** More effort makes no still PNG file larger, and it has the same pixels. So has a lossless WebP file at any quality. */
    efforts: {
        weight: 0.2,
        make(random) {
            const quality = random.one([1, 30, 75, 80, 90, 99]);
            // PNG files only get more time if they have a table of colors, which a reduction usually takes away.
            if (random.often(35)) { const example = chosen(random, () => ({ format: "png", quality }), { most: 12000, moving: true }); example.source.numbers.count = random.between(2, 8); return example; }
            return random.often(30) ? chosen(random, () => ({ format: "png", quality })) : { ...chosen(random, undefined, { kind: random.one(["pixels", "chart", "icon", "gradient", "text", "screen"]) }), options: { format: "png", quality } };
        },
        async holds(example, engine) {
            const { file } = await fileFor(example), size = sizeOf(example.options), { quality } = example.options, [a, b] = ["balanced", "small"].map(effort => engine.convert(file, { ...size, format: "png", effort }).data);
            // Frames are searched one after the other. So an animation can end a little larger: 5 of 1,458, by at most 0.15 %.
            insist(b.length <= a.length + (example.source.numbers.move ? 50 + a.length / 200 : 0), `effort: "small" makes a PNG file with ${b.length} instead of ${a.length} bytes`);
            const screens = found => screensOf(found).map(pixels => ({ w: found.w, h: found.h, pixels: Uint32Array.from(pixels, p => p < 0x1000000 ? 0 : p) })), exact = screens(readPng(a));
            const check = (found, what) => { insist(found.length === exact.length, `${what}: ${found.length} frames`); found.forEach((screen, i) => same(screen, exact[i], `${what}, frame ${i}`)); };
            check(screens(readPng(b)), "PNG with more effort");
            for (const effort of ["balanced", "small"]) check(screens(readWebp(engine.convert(file, { ...size, quality, effort, lossless: true }).data)), `lossless: true with ${effort}`);
        },
    },
    /** The kind of file that a picture gets isn't much larger than the others. An exact one is better in each way than a larger one with losses, but sizes are only estimated: of 8,386 examples, 81 were
     *  more than 5 % larger than an exact file, 28 more than 30 %, and the worst one 2.57 times. `colors: "simple"` changes no still WebP file, and no JPEG file below quality 90. */
    kinds: {
        weight: 0.2,
        make: random => chosen(random, wish => ({ format: "webp", quality: Math.min(99, wish.quality ?? 80) })),
        async holds(example, engine) {
            const { file } = await fileFor(example), { options } = example, [auto, exact, lossy] = [{}, { lossless: true }, { lossless: false }].map(more => engine.convert(file, { ...options, ...more }).data);
            insist(auto.length <= 3 * exact.length + 300, `${kindOfFile(auto)} with ${auto.length} bytes, but an exact file has ${exact.length}`);
            insist(auto.length <= 3.5 * lossy.length + 300, `${kindOfFile(auto)} with ${auto.length} bytes, but a lossy file has ${lossy.length}`);
            const simple = engine.convert(file, { ...options, colors: "simple" }).data, { quality } = options;
            insist(Buffer.from(simple).equals(Buffer.from(auto)), "colors: \"simple\" changes a WebP file of a still picture");
            if (quality > 89) return;
            const [j, s] = ["auto", "simple"].map(colors => engine.convert(file, { ...sizeOf(options), format: "jpeg", quality, colors }).data);
            insist(Buffer.from(j).equals(Buffer.from(s)), `at quality ${quality}, colors: "simple" changes a JPEG file`);
        },
    },
    /** A result that is converted again in its own size, with the same options, stays about as large and as good. */
    again: {
        weight: 0.2,
        make: random => chosen(random),
        async holds(example, engine) {
            const { file } = await fileFor(example), { width, height, ...rest } = example.options, exact = engine.convert(file, { ...sizeOf(example.options), format: "png" }).data, first = engine.convert(file, example.options).data, second = engine.convert(first, rest).data, third = engine.convert(second, rest).data;
            const [a, b] = await Promise.all([first, third].map(data => likeness(data, exact)));
            insist(third.length <= 1.3 * first.length + 600, `the third file has ${third.length} instead of ${first.length} bytes`);
            insist(b > Math.min(a, 45) - 15, `the third file is ${b.toFixed(1)} dB from the picture, and the first one ${a.toFixed(1)}`);
        },
    },
};
