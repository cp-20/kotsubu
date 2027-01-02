// Are the results of the built package right? For random pictures and options, native/proofs/Judge.lean
// looks at all claims of native/proofs/Spec/Results.lean: node judge.mjs [COUNT [SEED]]
// First come results with all sides from 1 to 5, in all formats. At most 40 mistakes get a line, or LINES of them.
//
// The definition asks for the pictures and weights between a source and its result. They come from here:
//   - The weights are those that judge.c gets from the package's own code, for each kernel.
//   - Results without losses show what the smaller pictures are. For others, the same conversion with
//     quality 100 shows them.
//   - loss.mjs looks for a way to compare a picture with losses with its source, and each screen of an animation.
//   - judge-photo.c runs the reader for JPEG files and takes everything from there.
//   - The source can have losses, too. Then a conversion to PNG shows the pixels of its frames.
// Nobody has to believe in them. If any of them make all claims true, the result is right.
//
// If memory runs out, the package tries again in a careful way, which needs less of it and gives other
// results. Some conversions start with this one.
//
// The definition also has to notice mistakes. So the result for another picture or for other options has
// to be wrong for the first ones.
import { execFile } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism } from "node:os";
import { join } from "node:path";
import { promisify } from "node:util";
import sharp from "sharp";
import { convert as attempt } from "../../../dist/engine/core.mjs";
import { chosen } from "../../../dist/engine/options.mjs";
import { factory } from "../../../test/engine.mjs";
import { convert as convertGiven, metadata, optimize as optimizeGiven } from "../../../dist/lite-node.mjs";
import { all as profiles, profileWith, same as srgb, withoutProfile, withProfile } from "../../../test/properties/profiles.mjs";
import { gifOf, padded } from "../../../test/screens.mjs";
import { compare, compareScreen, planesOf, valuesOf } from "./loss.mjs";
import { bmpFile, chance, during, edges, film, gifFile, jpegFile, many, movie, pngFile, readPng, recording, timesOf, webpFile, webpFrames } from "./sources.mjs";
import { wide } from "../wide.mjs";
const convert = wide(convertGiven), optimize = wide(optimizeGiven);

const [count = 400, seed = 1] = process.argv.slice(2).map(Number);
const effort = process.env.EFFORT;
if (effort !== undefined && !["fast", "balanced", "small"].includes(effort)) throw new Error(`EFFORT must be fast, balanced or small: ${effort}`);
const colors = process.env.COLORS;
if (colors !== undefined && !["simple", "auto", "fine"].includes(colors)) throw new Error(`COLORS must be simple, auto or fine: ${colors}`);
const wanted = { ...effort && { effort }, ...colors && { colors } };
/** The quality whose limits a file has to keep: one color for 2 × 2 pixels is less than what a JPEG file has from quality 90 on (docs/correctness.md). */
const limitsOf = ({ format, quality = 80 }) => colors === "simple" && format.endsWith("jpeg") && quality >= 90 ? 66 : quality;
const build = new URL("../../../build/", import.meta.url).pathname, program = build + "native/lake/bin/judge", folder = build + "readers/judge";
const parts = await (await import(join(folder, "parts.mjs"))).default();
const random = chance(seed), { some, one } = random;
const engine = factory()();

// What the second attempt gives if the first one needs too much memory
function carefully(input, options) {
    const { format, quality, width = 0, height = 0 } = options;
    const { status, kind, ...result } = attempt(engine, input, "", { format, quality, width, height, ways: chosen(options), careful: 1 });
    if (status) throw new Error(`status ${status} for ${format}`);
    return { ...result, format: kind, contentType: `image/${kind}` };
}

/* ---- The pictures between ---- */

const u32 = (...values) => Buffer.from(Int32Array.from(values).buffer);
const list = all => Buffer.concat([u32(all.length), ...all]);
const picture = ({ w, h, pixels }) => Buffer.concat([u32(w, h), pixels]);
const shown = async file => readPng(Buffer.from((await convert(file, { format: "png" })).data));
/** The same during each of these times */
const shownDuring = async (file, times) => { const { data } = await convert(file, { format: "png" }), png = Buffer.from(data); return during(readPng(png), timesOf(png), times); };

// A block from judge.h
function take(at) {
    if (!at) return;
    const all = Buffer.from(parts.HEAPU8.slice(at + 4, at + 4 + parts.HEAP32[at >> 2]));
    parts._free(at);
    return all;
}
// What judge-photo.c says about a file
function look(input, see) {
    const file = parts._malloc(input.length);
    parts.HEAPU8.set(input, file);
    const all = take(see(file, input.length));
    parts._free(file);
    return all;
}
const kernels = { average: 0, lanczos: 1, sparse: 2 };
const weights = (kernel, from, to, most, side) => take(parts._weights(kernels[kernel], from, to, most, side));
function reduction(kernel, [w, h], [outW, outH], rows) {
    const [across, down] = [0, 1].map(down => kernel === "lanczos" ? parts._block_side(w, h, outW, outH, down) : 1);
    return Buffer.concat([u32(kernels[kernel]), weights(kernel, w, outW, 1 << 14, across), weights(kernel, h, outH, rows, down)]);
}

// All weights that the package could have used for a smaller picture. For averages, there are different
// ones for opaque pictures.
function reductions([w, h], [outW, outH], moving) {
    if (w === outW && h === outH || w < outW || h < outH) return [list([])];
    const average = h > 64 * outH ? "sparse" : "average", kinds = [...moving ? [] : [["lanczos", 1 << 14]], [average, 257], [average, 254]];
    return kinds.map(([kernel, rows]) => list([reduction(kernel, [w, h], [outW, outH], rows)]));
}

const jpegs = ["jpeg", "baseline-jpeg"];
/** A way for a still picture with losses. What is missing is how to compare it with `want`, the smaller picture, or with one made from the planes
 * of the source, if it has some. */
const compared = (before, want, format, planes) => ({ before, want: jpegs.includes(format) ? onWhite(want) : want, planes });
/** The end of the evidence: how to compare a result with losses, and whether that is with a picture made from planes */
const end = (all = [], planes = false) => Buffer.concat([list(all), u32(planes ? 1 : 0)]);
/** JPEG has no alpha. */
const onWhite = ({ w, h, pixels }) => ({ w, h, pixels: pixels.map((v, i) => i % 4 === 3 ? 255 : Math.round((v * pixels[i | 3] + 255 * (255 - pixels[i | 3])) / 255)) });

// Everything between a photo and its result
function photo(input, { format }, { width: w, height: h }, lossy) {
    // For results with losses, these are the pixels of one without any.
    const all = look(input, (file, size) => parts._photo(file, size, w, h, format === "png"));
    if (!all) throw new Error("The reader refuses a photo.");
    return [lossy ? compared(all, { w, h, pixels: all.subarray(-4 * w * h) }, format, true) : Buffer.concat([all, end()])];
}

// Everything between a source and its result, once for each kernel
async function between({ input, size, turned, options }, result) {
    const [w, h] = size;
    const goal = turned ? [result.height, result.width] : [result.width, result.height];
    // Pixels of a file without losses are in the file, so nothing has to say what they are.
    const from = input[0] === 82 ? webpFrames(input, w, h) : [];
    // A wrong result can be larger than its source. The reader never has to make such a picture.
    const larger = goal[0] > w || goal[1] > h, own = turned ? { width: h, height: w } : { width: w, height: h };
    const { quality = 80, format } = options, still = result.frames === 1, lossy = jpegs.includes(format) || format === "webp" && quality < 100;
    if (input[0] === 255) return photo(input, options, larger ? own : result, lossy);
    const frames = from.some(frame => frame.lossy) ? await Promise.all(from.map(async ({ file, lossy }) => lossy ? picture((await shown(file))[0]) : u32(0, 0))) : [];
    const times = timesOf(input), screens = lossy ? await shownDuring((await convert(input, { ...options, format: "webp", quality: 100 })).data, times) : [];
    return reductions(size, goal, !still).map(weights => {
        const before = Buffer.concat([u32(8, 0, 1), list(frames), weights, list(screens.map(picture))]);
        return !lossy ? Buffer.concat([before, end()]) : still ? compared(before, screens[0], format, from.length === 1 && from[0].lossy) : { before, screens, times };
    });
}

/* ---- Random jobs ---- */

// A file of some kind with this picture or animation
const files = {
    png: pngFile, gif: gifFile, recording: gifFile, bmp: bmpFile,
    // One of our own
    webp: async (m, quality) => Buffer.from((await convert(pngFile(m), { quality })).data),
    jpeg: async (m, quality) => Buffer.from((await convert(pngFile(m), { format: "jpeg", quality })).data),
    // By another program with many options
    photo: ({ w, h, frames: [{ pixels }], orientation }, { space, ...options }) => sharp(pixels, { raw: { width: w, height: h, channels: 4 } })
        .removeAlpha().toColourspace(space).withMetadata({ orientation }).jpeg(options).toBuffer(),
    rare: jpegFile,
    // Frames with and without losses, in any place and with any alpha
    mixed: async (m, quality) => webpFile({ ...m, frames: await Promise.all(m.frames.map(async (f, i) => {
        const { data } = await convert(pngFile({ w: f.w, h: f.h, frames: [f] }), { quality: i % 3 ? quality : 100 });
        return { ...f, file: Buffer.from(data) };
    })) }),
};
const encoding = () => ({
    space: one(["srgb", "srgb", "srgb", "b-w", "cmyk"]), quality: 1 + some(100), progressive: !some(2), chromaSubsampling: one(["4:2:0", "4:4:4"]),
    optimiseScans: !some(2), optimiseCoding: !!some(4), trellisQuantisation: !some(2), overshootDeringing: !some(2), quantisationTable: some(9),
});
const unusual = () => {
    const scans = one(["one", "each", "progressive", "many"]);
    return { bits: one([8, 12, 12]), step: 1 + some(some(3) ? 8 : 100), scans, every: some(3) ? 0 : 1 + some(9), factors: one([
        [[1, 1]], [[2, 2], [1, 1], [1, 1]], [[1, 1], [2, 2], [1, 1]], [[4, 1], [1, 1], [2, 1]], [[1, 4], [1, 2], [1, 1]], [[1, 1], [3, 1], [1, 1]],
        [[2, 1], [1, 2], [1, 1]], [[1, 1], [1, 1], [1, 1], [1, 1]], [[2, 2], [1, 1], [1, 1], [2, 2]]]) };
};
function describe() {
    const kind = one(["png", "png", "gif", "recording", "bmp", "webp", "mixed", "jpeg", "photo", "photo", "rare"]), side = some(8) ? 48 : 150;
    const rules = { simple: kind === "gif", opaque: ["bmp", "photo", "rare"].includes(kind), even: kind === "mixed" };
    const noisy = ["png", "gif", "recording", "webp"].includes(kind) && !some(3);
    const m = noisy ? film(random, side, kind === "recording", kind === "gif" || kind === "recording") : kind === "recording" ? recording(random, side) : movie(random, ["bmp", "jpeg", "photo", "rare"].includes(kind) || kind !== "mixed" && some(3) ? 1 : 2 + some(5), { side, ...rules });
    if (!["png", "photo", "rare"].includes(kind)) m.orientation = 1;
    // Most profiles are like those of programs. The others have no tags.
    const known = m.profile && Object.values(profiles)[(m.profile.length - 132) / 4];
    if (known) m.profile = profileWith(known);
    const formats = ["webp", "webp", "png"];
    if (m.frames.length === 1) formats.push("jpeg", "baseline-jpeg");
    const options = { format: one(formats), quality: one([1 + some(100), 80, 90, 100]), ...wanted }, careful = !some(4);
    if (some(3)) options.width = 1 + some(60);
    if (!some(3)) options.height = 1 + some(60);
    return { kind, m, options, careful, own: kind === "photo" ? encoding() : kind === "rare" ? unusual() : one([100, 1 + some(99)]) };
}
// An animation of single colors for by × by pixels each. The last one changes by a single level, which nobody sees. So a lossy
// result stores all of its frames without losses, and leaves this out.
function quiet({ some }, w, h, by) {
    const colors = Array.from({ length: w * h }, () => [40 + some(170), 40 + some(170), 40 + some(170)]), frames = [0, 1, 1].map(more => {
        const at = i => Math.floor(i / by), pixels = Buffer.from(Array.from({ length: w * h * by * by }, (_, i) => {
            const place = at(Math.floor(i / (w * by))) * w + at(i % (w * by)), [r, g, b] = colors[place];
            return [r, g, place === w * h - 1 ? b + more : b, 255];
        }).flat());
        return { x: 0, y: 0, w: w * by, h: h * by, pixels, delay: 10, unit: 100, gone: 0, blend: 0 };
    });
    return { w: w * by, h: h * by, frames, plays: 1, shared: false, orientation: 1 };
}
// Still pictures and animations that become as small as possible: each side has 1 to 5 pixels.
function* tiny(random) {
    const { some } = random;
    for (let width = 1; width <= 5; width++) for (let height = 1; height <= 5; height++) for (const format of ["webp", "png", "jpeg", "baseline-jpeg"]) {
        const by = 1 + some(9), side = [width * by, height * by], options = { format, quality: 80, width, height, ...wanted }, one = { careful: false, own: 100 };
        yield { ...one, kind: "png", m: { ...movie(random, 1, { side }), orientation: 1 }, options };
        if (format.endsWith("jpeg")) continue;
        yield { ...one, kind: "png", m: film(random, side, false, false), options };
        yield { ...one, kind: "gif", m: film(random, side, false, true), options };
        yield { ...one, kind: "recording", m: film(random, side, true, true), options };
        for (const kind of ["png", "gif"]) yield { ...one, kind, m: quiet(random, width, height, by), options };
    }
}
// Small changes at the edges, from pixels of a PNG or WebP file and from planes of a GIF file
function* corners(random) {
    for (let i = 0; i < 40; i++) {
        const kind = ["png", "webp", "png", "gif"][i % 4];
        yield { kind, m: edges(random, kind === "gif"), options: { format: "webp", quality: [80, 60, 89, 95, 100][i % 5], ...wanted }, careful: i % 3 === 2 || i % 10 === 4, own: 100 };
    }
}
async function complete({ kind, m, options, careful, own }) {
    const input = await files[kind](m, own), way = careful ? carefully : convert;
    return { input, size: [m.w, m.h], turned: m.orientation > 4, options, convert: way, result: await way(input, options) };
}

/* ---- Mistakes ---- */

// Another job, whose result isn't right for the first one, and a claim that says so. There is none if the
// first one has nothing to change.
const still = "each sample is right|the frames have the pixels of the file|the result has weighted means of the pixels|the errors are small enough|a lossy picture has|a lossless result|what stays|a frame hides|a lossy result keeps alpha";
/** Is this JPEG file progressive? The segment with its size says so. */
function progressive(file) {
    for (let at = 2; ; at += 2 + file.readUInt16BE(at + 2)) if (file[at + 1] === 0xc0 || file[at + 1] === 0xc2) return file[at + 1] === 0xc2;
}
const painted = (job, change) => ({ ...job, m: { ...job.m, frames: job.m.frames.map(f => ({ ...f, pixels: change(Buffer.from(f.pixels)) })) } });
const moving = (job, change) => job.m.frames.length > 1 && { ...job, m: { ...job.m, ...change(job.m) } };
const mistakes = {
    "darker colors": [still, job => job.options.quality >= 60 && painted(job, pixels => pixels.map((v, i) => i % 4 < 3 ? v >> 2 : v))],
    "less alpha": [still, job => ["png", "webp"].includes(job.kind) && painted(job, pixels => pixels.map((v, i) => i % 4 < 3 ? v : v >> 1))],
    "a longer time": ["each frame has its time", job => moving(job, ({ frames }) => ({ frames: frames.map((f, i) => i ? f : { ...f, delay: f.delay + f.unit }) }))],
    "another number of repetitions": ["it plays as often", job => moving(job, ({ plays }) => ({ plays: plays + 1 }))],
    "a missing frame": ["each frame of the source is there|each frame has its time", job => moving(job, ({ frames }) => ({ frames: frames.slice(1).map((f, i) => i ? f : { ...frames[0], ...f, ...["x", "y", "w", "h", "pixels"].reduce((all, key) => ({ ...all, [key]: frames[0][key] }), {}) }) }))],
    "no profile": ["it keeps the color profile", job => job.m.profile && { ...job, m: { ...job.m, profile: undefined } }],
    "another orientation": [still + "|the size is right", job => ["png", "photo", "rare"].includes(job.kind) && { ...job, m: { ...job.m, orientation: job.m.orientation % 8 + 1 } }],
    "a smaller size": ["the size is right", (job, { width }) => width > 1 && { ...job, options: { ...job.options, width: width - 1 } }],
    // Each screen counts. Nothing is behind the last one.
    "a darker last screen": [still, job => job.options.quality >= 60 && moving(job, ({ frames }) => ({ frames: frames.map((f, i) => i < frames.length - 1 ? f : { ...f, pixels: Buffer.from(f.pixels.map((v, i) => i % 4 < 3 ? v >> 2 : v)) }) }))],
    "another format": ["the format is the one that was asked for|only files for new programs have no colors", job => ({ ...job, options: { ...job.options, format:
        { webp: "png", png: "webp", jpeg: "baseline-jpeg", "baseline-jpeg": "jpeg" }[job.options.format] } })],
};

/* ---- What the definition says ---- */

rmSync(join(folder, "jobs"), { recursive: true, force: true });
mkdirSync(join(folder, "jobs"));
// The files for a job with a result, and with all evidence that anybody could have for it
// Results of photos that have larger errors than Loss.lean allows, with the first digits of the SHA-256 of the source. They fit neither the
// pixels nor the planes of their source, and we do not know why. If the package gets the pixels of these photos, its results are right.
const known = new Set(["d9b5e6a7a0fc webp 90 0 0", "9656dcdf0f22 webp 79 0 0"]);
let next = 0;
const open = [];   // ways that need the values of the result
function write({ input, options: { format, quality: asked, width = 0, height = 0 } }, result, ways) {
    const quality = limitsOf({ format, quality: asked });
    const name = join(folder, "jobs", String(next++));
    writeFileSync(`${name}.source`, input);
    writeFileSync(`${name}.result`, result.data);
    ways.forEach((way, i) => way.before ? open.push({ name: `${name}.${i}`, result: `${name}.result`, source: `${name}.source`, quality, ...way }) : writeFileSync(`${name}.${i}`, way));
    writeFileSync(name, [`${name}.source`, `${name}.result`, ways.map((_, i) => `${name}.${i}`).join(" "), [format, quality, width, height].join(" "),
        [result.format, result.contentType, result.width, result.height, result.frames].join(" ")].join("\n"));
    return name;
}

// Do the other functions agree with convert()? optimize() only replaces a file by a smaller one. Instead of a JPEG source, it can give
// one with the same pixels in fewer bytes.
// The profile can be a shorter one now, and sharp would apply it.
const pixelsOf = file => sharp(withoutProfile(Buffer.from(file))).rotate().raw().toBuffer({ resolveWithObject: true });
async function isRepacked(best, input, converted) {
    if (best.action !== "repacked" || best.format !== "jpeg" || best.data.length >= Math.min(input.length, converted.length)) return false;
    const [a, b] = await Promise.all([best.data, input].map(pixelsOf));
    return a.info.width === best.width && a.info.height === best.height && a.data.equals(b.data);
}
async function agree({ kind, m, options }, { input, turned }, result) {
    const { width, height } = options, about = await metadata(input, { width, height }), best = await optimize(input, options);
    const [originalWidth, originalHeight] = turned ? [m.h, m.w] : [m.w, m.h], { width: w, height: h, frames } = result;
    const expected = { format: { photo: "jpeg", rare: "jpeg", mixed: "webp", recording: "gif" }[kind] ?? kind, byteLength: input.length, width: w, height: h, originalWidth, originalHeight };
    if (about.frames < frames || !Object.entries(expected).every(([name, value]) => about[name] === value)) return false;
    return Buffer.from(best.data).equals(result.data.length < input.length ? result.data : input) || (expected.format === "jpeg" && await isRepacked(best, input, result.data));
}

const checks = [], found = [];   // the name of a job, its text, and what should be wrong with it

// Small animations of 500 ms for each screen, whose pixels at x,y are at(x, y, k)
const small = (w, h, n, at, quality, { kind = "png", width } = {}) => complete({ kind, options: { format: "webp", quality, width, ...wanted }, m: { w, h, plays: 0, frames: Array.from({ length: n }, (_, k) =>
    ({ x: 0, y: 0, w, h, delay: 1, unit: 2, gone: 0, blend: 0, pixels: Buffer.from(Array.from({ length: w * h }, (_, i) => at(i % w, Math.floor(i / w), k)).flat()) })) } });
// Changes that everybody sees although the mean stays the same, after another screen. Red and green of the same brightness change places,
// and every other pixel can be faint, or they do so slowly. Or random colors of the same brightness change places in 2 × 2 pixels. In others, one pixel is
// alone between transparent ones, or a gray area gets stripes. The definition has to refuse a result that keeps the screen `held` from there on.
// It allows some of them, as in a still picture: opaque colors that change places in 2 × 2 pixels, because these can share a color, and a single pixel.
const swapped = alpha => (x, y, k) => !k ? [255, 255, 255, 255] : [...(x + k) % 2 ? [255, 0, 0] : [0, 130, 0], x % 2 ? alpha : 255];
const slowly = (x, y, k) => {
    const t = Math.min(255, 4 * k - 4), green = Math.round(t * 2104 / 4130);
    return !k ? [255, 255, 255, 255] : x % 2 ? [t, 130 - green, 0, 255] : [255 - t, green, 0, 255];
};
const own = chance(5);   // so that the random jobs stay the same
const exchanged = alphas => {
    const colors = many(8 * 4, () => {
        const red = own.some(256), blue = own.some(256);
        return [red, Math.round(200 - (2104 * red + 802 * blue) / 4130), blue];
    });
    return (x, y, k) => !k ? [255, 255, 255, 255] : [...colors[4 * (8 * (y >> 1) + (x >> 1)) % 32 + ((x & 1) + 2 * (y & 1) + k & 3)], alphas[(x + 2 * y) % alphas.length]];
};
const alone = color => (x, y, k) => x || y ? [0, 0, 0, 0] : [...k ? color : [100, 100, 100], 255];
// The first screen has so many grays that the GIF file isn't read as pixels.
const striped = size => (x, y, k) => Array(4).fill(255).fill(!k ? 200 + x + 3 * y : k < 2 ? 128 : Math.floor(x / size) % 2 ? 135 : 121, 0, 3);
const visible = [...[1, 16, 128, 255].flatMap(alpha => [80, 90, 99].map(quality => [`red and green with alpha ${alpha}`, 8, 3, 1, quality, swapped(alpha)])),
    ...[80, 90, 99].map(quality => ["red and green, slowly", 8, 65, 1, quality, slowly]),
    ...[[255], [255, 128, 1], [0, 255, 0, 0, 255]].flatMap(alphas => [50, 80, 90].map(quality => [`random colors with alpha ${alphas}`, 16, 3, 1, quality, exchanged(alphas), { allowed: alphas.length === 1 }])),
    ["a pixel alone", 8, 2, 0, 80, alone([100, 95, 124]), { allowed: true }], ["a pixel alone", 8, 2, 0, 50, alone([100, 92, 140]), { allowed: true }],
    ...[2, 4].map(columns => [`gray stripes of ${columns} columns in a smaller GIF file`, 32, 3, 1, 80, striped(2 * columns), { kind: "gif", width: 16 }])];
for (const [name, w, n, held, quality, at, way = {}] of visible) {
    const h = way.width ? 8 : 2, job = await small(w, h, n, at, quality, way), old = await small(w, h, n, (x, y, k) => at(x, y, Math.min(k, held)), quality, way);
    const text = `${name}, Q${quality}`, mistake = "a visible change left out";
    checks.push({ name: write(job, job.result, await between(job, job.result)), text });
    if (way.allowed) continue;
    checks.push({ name: write(job, old.result, await between(job, old.result)), text: `${text}, ${mistake}`, mistake, claim: "^(the errors are small enough for this quality(; |$))+$" });
}
// A result has no profile that says the same as sRGB, and has to keep every other one, or a short one that says the same.
for (const [name, how] of Object.entries(profiles)) for (const format of ["webp", "png", "jpeg"]) {
    const m = { w: 16, h: 8, frames: [{ x: 0, y: 0, w: 16, h: 8, pixels: Buffer.from(many(128, i => [16 * (i % 16), 90, 200, 255]).flat()), delay: 0, unit: 10, gone: 0, blend: 0 }], plays: 0, orientation: 1 }, profile = profileWith(how);
    const [job, without] = await Promise.all([{ ...m, profile }, m].map(m => complete({ kind: "png", m, options: { format, quality: 80 } }))), ways = await between(job, job.result), data = Buffer.from(without.result.data);
    checks.push({ name: write(job, job.result, ways), text: `the profile ${name}, ${format}` });
    checks.push({ name: write(job, { ...without.result, data: name in srgb ? withProfile(data, profile) : data }, ways), text: `the profile ${name}, ${format}`,
        mistake: name in srgb ? "a needless profile" : "a profile left out", claim: "it keeps the color profile$" });
    // The one of a screen becomes short. These have other colors, or another curve.
    if (name === "a screen of a Mac") for (const [mistake, wrong] of [["other colors", profiles["Display P3"]], ["another curve", { ...how, more: [], curve: "power", version: 4 }]])
        checks.push({ name: write(job, { ...without.result, data: withProfile(data, profileWith(wrong)) }, ways), text: `the profile ${name}, ${format}`, mistake, claim: "it keeps the color profile$" });
}
// Nobody sees that these stripes get one level of blue. No frame has losses, and still the second one can leave that out. With colors: "fine", it doesn't.
if (colors !== "fine") {
    const job = await small(32, 8, 2, (x, y, k) => x > 15 ? [0, 0, 0, 0] : x % 2 ? [100, 100, 100 + k, 255] : [255, 0, 0, 255], 80), file = Buffer.from(job.result.data);
    if (webpFrames(file, 32, 8).some(frame => frame.lossy) || (await shown(file)).at(-1).pixels[6] !== 100) throw new Error("These stripes should have no losses, and leave the change out");
    checks.push({ name: write(job, job.result, await between(job, job.result)), text: "a small change left out without losses" });
}
// Four columns change in one direction and the next four in the other one, more on the left than on the right. Both halves may stay, but the
// code only leaves out the right one.
{
    const job = await small(16, 4, 2, (x, y, k) => { const by = x & 4 ? -k : k; return [128 - by, 128 + by * (x < 8 ? 4 : 3), 128, 255]; }, 80);
    checks.push({ name: write(job, job.result, await between(job, job.result)), text: "a change that is only left out in one half" });
}
// Drawings that end anywhere within a square of 8 × 8, at the right or below. Every other line there is black, and the others are a bit lighter than the most
// frequent gray of the picture. As a lossless file with fewer colors, they must not all become this gray: the fewer pixels a square has, the less may change.
// If only one line is in the last squares, it has no waves whose loss would be allowed anyway.
{
    const grays = [0, 32, 64, 90, 154, 188, 220, 250];
    let lossless = 0;
    for (const quality of [90, 95]) for (let more = 1; more < 8; more++) for (const below of [false, true]) for (const by of [1, 2]) {
        const { some } = chance(by), cells = many(64, () => some(4) ? 120 : grays[some(8)]), [w, h] = below ? [16, 32 + more] : [32 + more, 16];
        const at = (x, y) => {
            const left = below ? h - 1 - y : w - 1 - x, base = cells[(y >> 2) % 8 * 8 + (x >> 2) % 8];
            return Array(4).fill(255).fill(left < more + more % 2 ? left % 2 ? 0 : 126 : base !== 120 && some(100) < 30 ? Math.min(255, Math.max(0, base + some(11) - 5)) : base, 0, 3);
        };
        const job = await small(w, h, 1, at, quality);
        lossless += Buffer.from(job.result.data).includes("VP8L");
        checks.push({ name: write(job, job.result, await between(job, job.result)), text: `a drawing of ${w} × ${h} pixels that ends within a square, Q${quality}` });
    }
    if (lossless < 28) throw new Error(`Only ${lossless} of 56 drawings are lossless files`);
}
// Most pixels are nearly transparent, and look almost like the most frequent color. If all of them became this color, each would change by less than a
// level, but that would be much of the little that one sees of them.
for (const quality of [90, 95]) for (const alpha of [8, 16, 32]) for (const [w, h] of [[16, 8], [19, 13]]) {
    const { some } = chance(7), job = await small(w, h, 1, x => [...x % 8 ? many(3, () => 219 + some(3)) : [206, 206, 206], alpha], quality);
    checks.push({ name: write(job, job.result, await between(job, job.result)), text: `a faint picture of ${w} × ${h} pixels with alpha ${alpha}, Q${quality}` });
}
// Soft shadows and edges whose alpha has moved, in files with and without losses. It may be 8 levels off, but each rule has to hold in front of every color. Nothing and everything have
// to stay as they are. At quality 30, 9 levels are no error by any other rule.
{
    const { some } = chance(11), sides = [[16, 8], [11, 13]], claims = { moved: "^alpha moves by 8 levels at most, and never from or to an end$", error: "^the errors are small enough for this quality$" };
    const soft = (w, h, color) => (x, y) => [...color(x, y), Math.max(0, Math.min(255, Math.round(290 - 330 * Math.hypot(x / w, y / h))))];
    const colors = { black: () => [0, 0, 0], white: () => [255, 255, 255], colored: (x, y) => [40 + 9 * x, 220 - 12 * y, 90 + 5 * x] };
    const dot = (by, x, y, a) => x % 8 === 3 && y % 8 === 3 && a > 20 && a < 235 ? by : 0;
    const ways = {
        "8 levels in a few pixels": [90, (x, y, a) => dot(y & 8 ? -8 : 8, x, y, a)],
        "one level everywhere": [80, (x, y, a) => a > 100 && a < 254 ? (x + y) % 2 ? 1 : -1 : 0],
        "9 levels in a few pixels": [30, (x, y, a) => dot(9, x, y, a), claims.moved],
        "an opaque pixel that isn't any more": [80, (x, y) => x || y ? 0 : -1, claims.moved],
        "a pixel that appears": [80, (x, y, a) => a ? 0 : 1, claims.moved],
        "8 levels everywhere": [90, (x, y, a) => a > 8 && a < 247 ? 8 : 0, claims.error],
        "random changes": [90, (x, y, a) => a > 20 && a < 235 && some(10) < 2 ? some(17) - 8 : 0, "either"],
        "many random changes": [90, (x, y, a) => a > 20 && a < 235 && some(10) < 8 ? some(17) - 8 : 0, "either"],
    };
    for (const [name, color] of Object.entries(colors)) for (const [w, h] of sides) for (const [how, [quality, by, claim]] of Object.entries(ways)) for (const lossless of [true, false]) {
        const at = soft(w, h, color), job = await small(w, h, 1, at, quality), moved = (x, y) => { const c = at(x, y); return [...c.slice(0, 3), c[3] + by(x, y, c[3])]; };
        const { input } = await small(w, h, 1, moved, quality), data = await convert(input, { format: "webp", quality: lossless ? quality : 95, lossless, ...wanted });
        // Kotsubu would move alpha once more.
        if (!lossless) data.data = await sharp(input).webp({ quality: 95 }).toBuffer();
        checks.push({ name: write(job, data, await between(job, data)), text: `a ${name} shadow of ${w} × ${h} pixels, Q${quality}, ${lossless ? "without" : "with"} losses, ${how}`,
            ...claim === "either" ? { either: true } : claim && { mistake: `alpha: ${how}`, claim } });
    }
}
const first = [...tiny(chance(seed)), ...corners(chance(seed))];
for (let i = -first.length; i < count; i++) {
    const job = i < 0 ? first.at(i) : describe(), { result, ...done } = await complete(job), text = `${job.kind}, ${job.careful ? "carefully, " : ""}${JSON.stringify(job.options)}`;
    const ways = await between(done, result);
    checks.push({ name: write(done, result, ways), text, known: known.has([createHash("sha256").update(done.input).digest("hex").slice(0, 12), job.options.format, job.options.quality, job.options.width ?? 0, job.options.height ?? 0].join(" ")) });
    if (!job.careful && !await agree(job, done, result)) found.push(`${checks.at(-1).name.slice(folder.length)} (${text}): metadata() or optimize() don't agree`);
    // In so few pixels, and in changes at the edges, a mistake can have no effect.
    if (i < 0) continue;
    const [mistake, [claim, change]] = one(Object.entries(mistakes)), other = change(job, result);
    if (!other) continue;
    const wrong = await complete(other);
    if (Buffer.from(wrong.result.data).equals(result.data)) continue;
    // With few pixels, a "jpeg" file has a single scan, too. So a baseline one is also right, and only differs if the other one has no colors.
    if (mistake === "another format" && job.options.format === "jpeg" && !progressive(Buffer.from(result.data))) continue;
    checks.push({ name: write(done, wrong.result, [...await between(done, wrong.result), ...await between(wrong, wrong.result)]), text: `${text}, ${mistake}`, mistake, claim });
}

// If a frame of an opaque GIF file is cleared, a later one can have a hole, and then the conversion starts again in another way. Its file can be smaller than
// what was there before, so optimize() has to wait for the end. The size of these files is just above that of the result, or a bit more.
let late = 0;
for (let i = 0; i < 24; i++) {
    const { some } = own, w = 1 + some(3), h = 1 + some(3), n = 30 + some(40), hole = n - 1 - some(8), same = 1 + some(5);
    const colors = Array.from({ length: 256 }, (_, k) => k < 6 ? [k * 51, 255 - k * 40, k * 97 & 255] : [k, k, k]), options = { format: "webp", quality: 80, ...wanted };
    const file = gifOf(w, h, colors, Array.from({ length: n }, (_, k) => ({ x: 0, y: 0, w, h, delay: 10, gone: k === hole - 1 ? 2 : 1, none: k === hole ? 0 : undefined,
        indices: Array.from({ length: w * h }, (_, at) => k === hole && at === 0 ? 0 : (Math.floor(k / same) + at) % 6) })));
    const result = await convert(file, options), least = Math.max(result.data.length + 1 + some(2) * some(200), file.length + 5), input = padded(file, least);
    late += result.data.length < input.length;
    if (!await agree({ kind: "gif", m: { w, h }, options }, { input }, result)) found.push(`a GIF file of ${w} × ${h} pixels with ${n} frames and a hole in frame ${hole + 1}: optimize() doesn't agree`);
}
if (late < 20) throw new Error("Most of these files should get smaller");

const run = promisify(execFile), noticed = {}, cpus = Math.max(1, Number(process.env.CPUS) || availableParallelism());
/** A program gets some of these at once, and there is one for each CPU. */
async function each(all, n, work) {
    let at = 0;
    await Promise.all(Array.from({ length: cpus }, async () => { while (at < all.length) await work(all.slice(at, at += n)); }));
}
await each([...new Set(open.map(way => way.result))], 40, files => run(program, ["--values", ...files]));
const enough = found => found && found.need <= 1, fits = new Set();   // the files for which loss.mjs has found a way
const direct = [];   // Those that need more than the limits: maybe they follow the planes of their source.
for (const { name, result, source, quality, before, want, planes, screens, times } of open) {
    const file = valuesOf(readFileSync(`${result}.values`));
    if (screens) {
        // A mistake can have another size, or other frames.
        const found = file.screens && during(file.screens, timesOf(readFileSync(result)), times), fits = found?.length === screens.length && screens.every(({ w, h }) => w === file.w && h === file.h);
        writeFileSync(name, Buffer.concat([before, end(fits ? screens.map((screen, i) => compareScreen(screen, found[i], quality).choice) : [])]));
        continue;
    }
    if (!file.kind) ({ pixels: file.pixels } = (await shown(readFileSync(result)))[0]);
    // A mistake can have another size.
    const found = file.w === want.w && file.h === want.h && compare(want, file, quality);
    writeFileSync(name, Buffer.concat([before, end(found ? [found.choice] : [])]));
    if (enough(found)) fits.add(result);
    if (planes && file.kind && found && !enough(found)) direct.push({ name, source, quality, before, file });
}
let followed = 0;
await each(direct, 1, async ([{ name, source, quality, before, file }]) => {
    const { w, h } = file, size = [w, h, file.shared ? 1 : 0].map(String);
    await run(program, ["--planes", ...size, source]);
    const want = planesOf(readFileSync([source, ...size, "planes"].join(".")), w, h), found = want && compare(want, file, quality);
    if (!enough(found)) return;
    writeFileSync(name, Buffer.concat([before, end([found.choice], true)]));
    followed++;
});
let right = 0, expected = 0, both = [0, 0];
await each(checks, 10, async some => {
    // It ends with 1 if a result isn't right. If it stops earlier, some answers are missing.
    const { stdout } = await run(program, some.map(({ name }) => name), { maxBuffer: 1 << 26 }).catch(error => error.stdout ? error : Promise.reject(error)), lines = stdout.trim().split("\n");
    some.forEach(({ name, text, mistake, claim, known, either }, i) => {
        if (!lines[i]?.startsWith(name + ": ")) throw new Error(`No answer for ${name} (${text}), but: ${lines[i]}`);
        const answer = lines[i].slice(name.length + 2);
        if (either) {
            // Both programs have to agree.
            both[+(answer === "right")]++;
            if ((answer === "right") !== fits.has(`${name}.result`)) found.push(`${name.slice(folder.length)} (${text}): ${answer}, but loss.mjs says the opposite`);
        } else if (mistake) {
            noticed[mistake] = (noticed[mistake] ?? 0) + 1;
            if (!new RegExp(claim).test(answer)) found.push(`${name.slice(folder.length)} (${text}): ${answer}`);
        } else if (answer === "right") {
            right++;
            if (known) found.push(`${name.slice(folder.length)} (${text}): it is right now, so it isn't known any more`);
        } else if (known && answer === "the errors are small enough for this quality") expected++;
        else found.push(`${name.slice(folder.length)} (${text}): ${answer}`);
    });
});
for (const line of found.slice(0, Number(process.env.LINES) || 40)) console.log(line);
if (found.length) console.log(`${found.length} mistakes`);
if (!both[0] || !both[1]) { console.log(`Random changes of alpha should be right and wrong: ${both}`); found.push(""); }
console.log(`${checks.filter(({ mistake, either }) => !mistake && !either).length} results, ${right} of them are right, and ${expected} have errors that are known. ${followed} files, also with mistakes, only follow the planes of their source. Results with a mistake: ${Object.entries(noticed).map(([name, n]) => `${n} with ${name}`).join(", ")}`);
process.exitCode = found.length ? 1 : 0;
