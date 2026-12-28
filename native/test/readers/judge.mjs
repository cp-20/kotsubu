// Are the results of the built package right? For random pictures and options, native/proofs/Judge.lean
// looks at all claims of native/proofs/Spec/Results.lean: node judge.mjs [COUNT [SEED]]
// First come results with all sides from 1 to 5, in all formats. At most 40 mistakes get a line, or LINES of them.
//
// The definition asks for the pictures and weights between a source and its result. They come from here:
//   - The weights are those that judge.c gets from the package's own code, for each kernel.
//   - Results without losses show what the smaller pictures are. For others, the same conversion with
//     quality 100 shows them.
//   - loss.mjs looks for a way to compare a still picture with losses with its source.
//   - judge.c also makes the planes of the frames of a lossy animation with the encoder's own code.
//   - judge-photo.c runs the reader for JPEG files and takes everything from there.
//   - Opaque GIF animations become brightness and colors at once, without any pixels between. Then these
//     are the smaller pictures, and judge-gif.c makes them.
//   - A lossy animation can leave out what nobody sees, also if all of its frames are stored without
//     losses. The rule for that is here once more, so the pictures for which its screens stand are
//     known, too.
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
import { instantiate } from "../../../dist/engine/instance.mjs";
import { convert, metadata, optimize } from "../../../dist/lite-node.mjs";
import { gifOf, padded } from "../../../test/screens.mjs";
import { compare, valuesOf } from "./loss.mjs";
import { bmpFile, chance, edges, film, gifFile, jpegFile, many, movie, pngFile, readPng, recording, webpFile, webpFrames } from "./sources.mjs";

const [count = 400, seed = 1] = process.argv.slice(2).map(Number);
const build = new URL("../../../build/", import.meta.url).pathname, program = build + "native/lake/bin/judge", folder = build + "readers/judge";
const parts = await (await import(join(folder, "parts.mjs"))).default();
const random = chance(seed), { some, one } = random;
const engine = instantiate(new WebAssembly.Module(readFileSync(new URL("../../../dist/wasm/raster.wasm", import.meta.url))));

// What the second attempt gives if the first one needs too much memory
function carefully(input, { format, quality, width = 0, height = 0 }) {
    const { status, kind, ...result } = attempt(engine, input, "", { format, quality, width, height, careful: 1 });
    if (status) throw new Error(`status ${status} for ${format}`);
    return { ...result, format: kind, contentType: `image/${kind}` };
}

/* ---- The pictures between ---- */

const u32 = (...values) => Buffer.from(Int32Array.from(values).buffer);
const list = all => Buffer.concat([u32(all.length), ...all]);
const picture = ({ w, h, pixels }) => Buffer.concat([u32(w, h), pixels]);
const plane = (data, w, h) => Buffer.concat([u32(w, h), data]);
const shown = async file => readPng(Buffer.from((await convert(file, { format: "png" })).data));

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
const kernels = { average: 0, lanczos: 1, two: 2 };
const weights = (kernel, from, to, most, side) => take(parts._weights(kernels[kernel], from, to, most, side));
function reduction(kernel, [w, h], [outW, outH], rows) {
    const [across, down] = [0, 1].map(down => kernel === "lanczos" ? parts._block_side(w, h, outW, outH, down) : 1);
    return Buffer.concat([u32(kernels[kernel]), weights(kernel, w, outW, 1 << 14, across), weights(kernel, h, outH, rows, down)]);
}

// All weights that the package could have used for a smaller picture. For averages, there are different
// ones for opaque pictures.
function reductions([w, h], [outW, outH], moving) {
    if (w === outW && h === outH || w < outW || h < outH) return [list([])];
    const kinds = moving ? [["average", 257], ["average", 254], ["two", 257], ["two", 254]] : [["lanczos", 1 << 14], ["average", 257], ["average", 254]];
    return kinds.map(([kernel, rows]) => list([reduction(kernel, [w, h], [outW, outH], rows)]));
}

const whole = (n, unit) => Math.ceil(n / unit) * unit;

// The planes for which the levels of a frame stand, also where it only keeps what is on the screen
async function targets({ place: [left, top, w, h], lossy, moving, file }, screen) {
    if (!lossy || left + w > screen.w || top + h > screen.h) return list([]);
    const bgra = parts._malloc(4 * w * h), alpha = parts._malloc(w * h), own = (await shown(file))[0].pixels;
    for (let y = 0; y < h; y++)
        for (let x = 0; x < w; x++) {
            const i = w * y + x, [r, g, b, a] = screen.pixels.subarray(4 * ((top + y) * screen.w + left + x));
            parts.HEAPU8.set([b, g, r, a], bgra + 4 * i);
            // What a frame only keeps is there, but nobody sees it.
            parts.HEAPU8[alpha + i] = own[4 * i + 3] === 0 ? 0 : a;
        }
    const first = parts._planes(bgra, parts.HEAPU8.subarray(alpha, alpha + w * h).every(a => a === 255) ? 0 : alpha, w, h, +moving);
    // Colors have half the size. A side has whole squares.
    const sizes = [[whole(w, 16), whole(h, 16)], ...Array(2).fill([whole(w, 16) / 2, whole(h, 16) / 2])];
    let at = first;
    const all = list(sizes.map(([w, h]) => plane(Buffer.from(parts.HEAPU8.slice(at, at += w * h)), w, h)));
    [first, bgra, alpha].forEach(block => parts._free(block));
    return all;
}

// The brightness and colors that the package makes of an opaque screen at once
function video({ w, h, pixels }, [outW, outH], two) {
    const bgra = parts._malloc(4 * w * h), half = [outW + 1 >> 1, outH + 1 >> 1];
    for (let i = 0; i < pixels.length; i += 4) parts.HEAPU8.set([pixels[i + 2], pixels[i + 1], pixels[i], pixels[i + 3]], bgra + i);
    const first = parts._video_planes(bgra, w, h, outW, outH, two);
    let at = first;
    const all = [[outW, outH], half, half].map(([w, h]) => ({ w, h, data: Buffer.from(parts.HEAPU8.slice(at, at += w * h)) }));
    [bgra, first].forEach(block => parts._free(block));
    return all;
}
// A part of a plane in whole squares: the last column and row go on.
function cut({ w, data }, [left, top, across, down], side) {
    const size = [whole(across, side), whole(down, side)], out = Buffer.alloc(size[0] * size[1]);
    for (let y = 0; y < size[1]; y++)
        for (let x = 0; x < size[0]; x++) out[size[0] * y + x] = data[w * (top + Math.min(y, down - 1)) + left + Math.min(x, across - 1)];
    return plane(out, ...size);
}

/* ---- What a lossy animation leaves out ---- */

// Each frame is a list of planes { w, h, data, across, down, most, sum, ends }: groups with these sides, where a single value may
// differ by so much, and all n of them together by sum(n). Behind the end of a row, the last value goes on, or the group `ends`. A block of 8 × 2 pixels keeps its last values if that is so for all of its groups.
const copied = data => Object.getPrototypeOf(Uint8Array.prototype).slice.call(data);   // Buffer.slice() isn't a copy
function leaveOut(frames, w, h) {
    const last = frames[0].map(p => copied(p.data).fill(0));
    return frames.map(planes => {
        for (let y = 0; y < h; y += 2) for (let x = 0; x < w; x += 8) {
            const groups = planes.map(p => {
                const left = x * p.across >> 3, top = y * p.down >> 1, all = [];
                for (let k = 0; k < p.across * p.down; k++) if (!p.ends || left + k < p.w) all.push(Math.min(top + Math.floor(k / p.across), p.h - 1) * p.w + Math.min(left + k % p.across, p.w - 1));
                return all;
            });
            const same = planes.every((p, i) => {
                const off = groups[i].map(at => p.data[at] - last[i][at]);
                return off.every(v => Math.abs(v) <= p.most) && Math.abs(off.reduce((a, b) => a + b, 0)) <= p.sum(off.length);
            });
            if (!same) planes.forEach((p, i) => groups[i].forEach(at => last[i][at] = p.data[at]));
        }
        return last.map(copied);
    });
}
// Of brightness and colors. The brightness also has a limit for the sums of 2 × 2 pixels, and each color belongs to as many.
function leaveVideo(videos, [w, h], quality) {
    const step = parts._step(quality), across = 4 * Math.ceil(w / 8), down = h + 1 >> 1;
    const squares = ({ data }) => ({ w: across, h: down, across: 4, down: 1, most: step / 2, sum: () => Infinity, data: Int32Array.from({ length: across * down }, (_, i) =>
        [0, 1, 2, 3].reduce((sum, n) => sum + data[Math.min(2 * Math.floor(i / across) + (n >> 1), h - 1) * w + Math.min(2 * (i % across) + n % 2, w - 1)], 0)) });
    const rules = [{ across: 8, down: 2, most: step / 4, sum: () => step / 3 }, ...Array(2).fill({ across: 4, down: 1, most: step / 8, sum: n => n * step / 32, ends: true })];
    return leaveOut(videos.map(planes => [...planes.map((p, i) => ({ ...p, ...rules[i] })), squares(planes[0])]), w, h).map((all, k) => videos[k].map((p, i) => ({ ...p, data: all[i] })));
}
// Of pixels: their brightness and colors with the coefficients of the code, their alpha, and the pixels themselves
const VIDEO = [[2104, 4130, 802], [-1214, -2384, 3598], [3598, -3013, -585]], ONE = 8192;
function leavePixels(screens, quality) {
    const { w, h } = screens[0], step = parts._step(quality), part = Math.floor, free = { across: 8, down: 2, most: Infinity, sum: () => Infinity };
    const frames = screens.map(({ pixels }) => {
        const video = (k, x, y) => {
            const at = 4 * (Math.min(y, h - 1) * w + Math.min(x, w - 1));
            return pixels[at + 3] ? VIDEO[k].reduce((sum, n, c) => sum + n * pixels[at + c], 0) : 0;
        };
        // The code never leaves out a change if the green of a mean of 2 × 2 pixels, or of four of them together, differs by more
        // than this. These means are rounded up twice. Behind the last column and row, the last pixels go on.
        const middle = (a, b) => a + b + 1 >> 1, green = (x, y) => { const at = 4 * (Math.min(y, h - 1) * w + Math.min(x, w - 1)); return pixels[at + 3] && pixels[at + 1]; };
        const means = { w: 4 * Math.ceil(w / 8), h: h + 1 >> 1, across: 4, down: 1, most: part(part(step / 3) / 3) + 1, sum: () => part(part(step / 3) / 3) + 1 };
        const greens = Int32Array.from({ length: means.w * means.h }, (_, i) => { const x = 2 * (i % means.w), y = 2 * part(i / means.w); return middle(middle(green(x, y), green(x, y + 1)), middle(green(x + 1, y), green(x + 1, y + 1))); });
        const sums = [part(step / 3), step / 2, step / 2];
        return [...sums.map((most, k) => ({ w, h, across: 8, down: 2, most: part(step / 4) * ONE, sum: () => most * ONE, data: Int32Array.from({ length: w * h }, (_, i) => video(k, i % w, part(i / w))) })),
            // The same limit for each 2 × 2 pixels. Their sums are also there behind an odd side.
            ...[0, 1, 2].map(k => ({ ...means, most: step / 2 * ONE, sum: () => Infinity, data: Int32Array.from({ length: means.w * means.h }, (_, i) => [0, 1, 2, 3].reduce((all, n) => all + video(k, 2 * (i % means.w) + n % 2, 2 * part(i / means.w) + (n >> 1)), 0)) })),
            ...[3, 0, 1, 2].map(c => ({ ...free, ...c === 3 && { most: 0 }, w, h, data: Int32Array.from({ length: w * h }, (_, i) => pixels[4 * i + 3] && pixels[4 * i + c]) })), { ...means, data: greens }];
    });
    return leaveOut(frames, w, h).map(all => ({ w, h, pixels: Buffer.from(Uint8Array.from({ length: 4 * w * h }, (_, i) => all[[7, 8, 9, 6][i % 4]][i >> 2])) }));
}

const staying = (screens, held) => screens.map((_, k) => screens[Math.min(k, held)]);

// What this means for all screens and the frames of a result, for both kernels
async function filmed(input, size, goal, to, quality, held) {
    const screens = await shown(input), same = size[0] === goal[0] && size[1] === goal[1];
    if (goal[0] > size[0] || goal[1] > size[1] || screens.some(({ pixels }) => pixels.some((a, i) => i % 4 === 3 && a < 255))) return [];
    return ["average", "two"].map((kernel, two) => {
        const videos = screens.map(screen => video(screen, goal, two));
        const all = list(videos.map(planes => Buffer.concat([u32(1), ...planes.map(({ w, h, data }) => plane(data, w, h))])));
        const left = held === undefined ? leaveVideo(videos, goal, quality) : staying(videos, held);
        return Buffer.concat([u32(8, 0, 1), list([]), same ? list([]) : list([reduction(kernel, size, goal, 254)]), all,
            list(to.map(({ place: [x, y, w, h], lossy }, i) => list(!lossy || !left[i] ? [] : left[i].map((plane, k) =>
                k ? cut(plane, [x >> 1, y >> 1, w + 1 >> 1, h + 1 >> 1], 8) : cut(plane, [x, y, w, h], 16))))),
            list(left.map(planes => Buffer.concat([u32(1), ...planes.map(({ w, h, data }) => plane(data, w, h))]))), list([])]);
    });
}

const jpegs = ["jpeg", "baseline-jpeg"];
/** A way for a still picture with losses. What is missing is how to compare it with `want`, the smaller picture. */
const compared = (before, want, format) => ({ before: Buffer.concat([before, list([]), list([])]), want: jpegs.includes(format) ? onWhite(want) : want });
/** JPEG has no alpha. */
const onWhite = ({ w, h, pixels }) => ({ w, h, pixels: pixels.map((v, i) => i % 4 === 3 ? 255 : Math.round((v * pixels[i | 3] + 255 * (255 - pixels[i | 3])) / 255)) });

// Everything between a photo and its result
function photo(input, { format }, { width: w, height: h }, lossy) {
    // For results with losses, these are the pixels of one without any.
    const all = look(input, (file, size) => parts._photo(file, size, w, h, format === "png"));
    if (!all) throw new Error("The reader refuses a photo.");
    return [lossy ? compared(all, { w, h, pixels: all.subarray(-4 * w * h) }, format) : Buffer.concat([all, list([]), list([]), list([])])];
}

// Everything between a source and its result, once for each kernel. For a mistake, the screen `held` stays from there on.
async function between({ input, size, turned, options, convert }, result, held) {
    const [w, h] = size;
    const goal = turned ? [result.height, result.width] : [result.width, result.height];
    // Pixels of a file without losses are in the file, so nothing has to say what they are.
    const from = input[0] === 82 ? webpFrames(input, w, h) : [];
    const to = result.format === "webp" ? webpFrames(Buffer.from(result.data), result.width, result.height) : [];
    // A wrong result can be larger than its source. The reader never has to make such a picture.
    const larger = goal[0] > w || goal[1] > h, own = turned ? { width: h, height: w } : { width: w, height: h };
    const { quality = 80, format } = options, still = result.frames === 1, lossy = jpegs.includes(format) || format === "webp" && quality < 100;
    if (input[0] === 255) return photo(input, options, larger ? own : result, lossy);
    const frames = from.some(frame => frame.lossy) ? await Promise.all(from.map(async ({ file, lossy }) => lossy ? picture((await shown(file))[0]) : u32(0, 0))) : [];
    // An animation can leave something out, also if no frame has losses.
    const leaves = lossy && !still, screens = lossy ? await shown((await convert(input, { ...options, format: "webp", quality: 100 })).data) : [];
    const all = pictures => list(pictures.map(screen => Buffer.concat([u32(0), picture(screen)])));
    const aims = async pictures => list(pictures.length ? await Promise.all(to.map((frame, i) => targets(frame, pictures[i] ?? pictures[0]))) : []);
    const ways = lossy && still ? [] : [Buffer.concat([await aims(screens), list([]), list([])])];
    if (leaves) {
        const left = held === undefined ? leavePixels(screens, quality) : staying(screens, held);
        ways.push(Buffer.concat([await aims(left), all(left), list([])]));
    }
    const some = reductions(size, goal, result.frames > 1).flatMap(weights => {
        const before = Buffer.concat([u32(8, 0, 1), list(frames), weights, all(screens)]);
        return lossy && still ? [compared(before, screens[0], format)] : ways.map(way => Buffer.concat([before, way]));
    });
    return input[0] === 71 && leaves ? [...await filmed(input, size, goal, to, quality, held), ...some] : some;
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
    const formats = ["webp", "webp", "png"];
    if (m.frames.length === 1) formats.push("jpeg", "baseline-jpeg");
    const options = { format: one(formats), quality: one([1 + some(100), 80, 90, 100]) }, careful = !some(4);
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
        const by = 1 + some(9), side = [width * by, height * by], options = { format, quality: 80, width, height }, one = { careful: false, own: 100 };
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
        yield { kind, m: edges(random, kind === "gif"), options: { format: "webp", quality: [80, 60, 89, 95, 100][i % 5] }, careful: i % 3 === 2 || i % 10 === 4, own: 100 };
    }
}
async function complete({ kind, m, options, careful, own }) {
    const input = await files[kind](m, own), way = careful ? carefully : convert;
    return { input, size: [m.w, m.h], turned: m.orientation > 4, options, convert: way, result: await way(input, options) };
}

/* ---- Mistakes ---- */

// Another job, whose result isn't right for the first one, and a claim that says so. There is none if the
// first one has nothing to change.
const still = "each sample is right|the frames have the pixels of the file|the result has weighted means of the pixels|the levels|each level is right|its planes|the errors are small enough|a lossy picture has|a lossless result|what stays|a frame hides|a lossy result keeps alpha";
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
    "a missing frame": ["the number of frames is right", job => moving(job, ({ frames }) => ({ frames: frames.slice(1).map((f, i) => i ? f : { ...frames[0], ...f, ...["x", "y", "w", "h", "pixels"].reduce((all, key) => ({ ...all, [key]: frames[0][key] }), {}) }) }))],
    "no profile": ["it keeps the color profile", job => job.m.profile && { ...job, m: { ...job.m, profile: undefined } }],
    "another orientation": [still + "|the size is right", job => ["png", "photo", "rare"].includes(job.kind) && { ...job, m: { ...job.m, orientation: job.m.orientation % 8 + 1 } }],
    "a smaller size": ["the size is right", (job, { width }) => width > 1 && { ...job, options: { ...job.options, width: width - 1 } }],
    // The frames of an animation have the steps of their quality. A still picture may always be better.
    "another quality": ["the steps are those of the quality", job => job.m.frames.length > 1 && job.options.quality < 80 && { ...job, options: { ...job.options, quality: job.options.quality + 10 } }],
    "another format": ["the format is the one that was asked for|only files for new programs have no colors", job => ({ ...job, options: { ...job.options, format:
        { webp: "png", png: "webp", jpeg: "baseline-jpeg", "baseline-jpeg": "jpeg" }[job.options.format] } })],
};

/* ---- What the definition says ---- */

rmSync(join(folder, "jobs"), { recursive: true, force: true });
mkdirSync(join(folder, "jobs"));
// The files for a job with a result, and with all evidence that anybody could have for it
// Results of photos that have larger errors than Loss.lean allows, with the first digits of the SHA-256 of the source. Most of these
// photos have a color for each pixel. The reader makes half as many of them from the longest waves of each square, and that isn't the
// mean of 2 × 2 pixels. If the package gets the pixels of these photos instead, its results are right.
const known = new Set(["3bdbfabaf87c webp 90 0 34", "266b38bf16f8 jpeg 90 39 0", "d7c4eefb55d4 webp 80 39 0", "ee15ff67b437 webp 90 25 0", "0bd3a6ec125b webp 90 0 0", "b1f9aadb8a8b webp 90 45 0",
    "0fe356524ccf baseline-jpeg 85 0 0", "d9b5e6a7a0fc webp 90 0 0", "75253f111e5f webp 90 0 32", "0c4e6c2b6a84 jpeg 80 36 59", "f72729ac7548 webp 80 19 0", "9656dcdf0f22 webp 79 0 0"]);
let next = 0;
const open = [];   // ways that need the values of the result
function write({ input, options: { format, quality, width = 0, height = 0 } }, result, ways) {
    const name = join(folder, "jobs", String(next++));
    writeFileSync(`${name}.source`, input);
    writeFileSync(`${name}.result`, result.data);
    ways.forEach((way, i) => way.want ? open.push({ name: `${name}.${i}`, result: `${name}.result`, quality: quality ?? 80, ...way }) : writeFileSync(`${name}.${i}`, way));
    writeFileSync(name, [`${name}.source`, `${name}.result`, ways.map((_, i) => `${name}.${i}`).join(" "), [format, quality, width, height].join(" "),
        [result.format, result.contentType, result.width, result.height, result.frames].join(" ")].join("\n"));
    return name;
}

// Do the other functions agree with convert()? optimize() only replaces a file by a smaller one.
async function agree({ kind, m, options }, { input, turned }, result) {
    const { width, height } = options, about = await metadata(input, { width, height }), best = await optimize(input, options);
    const [originalWidth, originalHeight] = turned ? [m.h, m.w] : [m.w, m.h], { width: w, height: h, frames } = result;
    const expected = { format: { photo: "jpeg", rare: "jpeg", mixed: "webp", recording: "gif" }[kind] ?? kind, byteLength: input.length, width: w, height: h, frames, originalWidth, originalHeight };
    return Object.entries(expected).every(([name, value]) => about[name] === value) && Buffer.from(best.data).equals(result.data.length < input.length ? result.data : input);
}

const checks = [], found = [];   // the name of a job, its text, and what should be wrong with it

// Small animations of 500 ms for each screen, whose pixels at x,y are at(x, y, k)
const small = (w, h, n, at, quality, { kind = "png", width } = {}) => complete({ kind, options: { format: "webp", quality, width }, m: { w, h, plays: 0, frames: Array.from({ length: n }, (_, k) =>
    ({ x: 0, y: 0, w, h, delay: 1, unit: 2, gone: 0, blend: 0, pixels: Buffer.from(Array.from({ length: w * h }, (_, i) => at(i % w, Math.floor(i / w), k)).flat()) })) } });
// Changes that everybody sees although the mean stays the same, after another screen. Red and green of the same brightness change places,
// and every other pixel can be faint, or they do so slowly. Or random colors of the same brightness change places in 2 × 2 pixels. In others, one pixel is
// alone between transparent ones, or a gray area gets stripes. The definition has to refuse a result that keeps the screen `held` from there on.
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
    ...[[255], [255, 128, 1], [0, 255, 0, 0, 255]].flatMap(alphas => [50, 80, 90].map(quality => [`random colors with alpha ${alphas}`, 16, 3, 1, quality, exchanged(alphas)])),
    ["a pixel alone", 8, 2, 0, 80, alone([100, 95, 124])], ["a pixel alone", 8, 2, 0, 50, alone([100, 92, 140])],
    ...[2, 4].map(columns => [`gray stripes of ${columns} columns in a smaller GIF file`, 32, 3, 1, 80, striped(2 * columns), { kind: "gif", width: 16 }])];
for (const [name, w, n, held, quality, at, way = {}] of visible) {
    const h = way.width ? 8 : 2, job = await small(w, h, n, at, quality, way), old = await small(w, h, n, (x, y, k) => at(x, y, Math.min(k, held)), quality, way);
    const text = `${name}, Q${quality}`, mistake = "a visible change left out";
    checks.push({ name: write(job, job.result, await between(job, job.result)), text });
    // Every second way says that something is left out.
    const ways = (await between(job, old.result, held)).filter((_, i) => i % 2 || way.kind === "gif" && i < 2);
    checks.push({ name: write(job, old.result, ways), text: `${text}, ${mistake}`, mistake, claim: "^(what an animation leaves out is too small to see(; |$))+$" });
}
// Nobody sees that these stripes get one level of blue. No frame has losses, and still the second one can leave that out.
{
    const job = await small(16, 2, 2, (x, y, k) => x > 7 ? [0, 0, 0, 0] : x % 2 ? [100, 100, 100 + k, 255] : [255, 0, 0, 255], 80), file = Buffer.from(job.result.data);
    if (webpFrames(file, 16, 2).some(frame => frame.lossy) || (await shown(file)).at(-1).pixels[6] !== 100) throw new Error("These stripes should have no losses, and leave the change out");
    checks.push({ name: write(job, job.result, await between(job, job.result)), text: "a small change left out without losses" });
}
// Four columns change in one direction and the next four in the other one, more on the left than on the right. Both halves may stay, but the
// code only leaves out the right one.
{
    const job = await small(16, 4, 2, (x, y, k) => { const by = x & 4 ? -k : k; return [128 - by, 128 + by * (x < 8 ? 4 : 3), 128, 255]; }, 80);
    checks.push({ name: write(job, job.result, await between(job, job.result)), text: "a change that is only left out in one half" });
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
    // Without losses, the quality only says what an animation may leave out, and a better one leaves out less.
    if (mistake === "another quality" && wrong.result.format === "webp" && webpFrames(Buffer.from(wrong.result.data), wrong.result.width, wrong.result.height).every(frame => !frame.lossy)) continue;
    checks.push({ name: write(done, wrong.result, [...await between(done, wrong.result), ...await between(wrong, wrong.result)]), text: `${text}, ${mistake}`, mistake, claim });
}

// If a frame of an opaque GIF file is cleared, a later one can have a hole, and then the conversion starts again in another way. Its file can be smaller than
// what was there before, so optimize() has to wait for the end. The size of these files is just above that of the result, or a bit more.
let late = 0;
for (let i = 0; i < 24; i++) {
    const { some } = own, w = 1 + some(3), h = 1 + some(3), n = 30 + some(40), hole = n - 1 - some(8), same = 1 + some(5);
    const colors = Array.from({ length: 256 }, (_, k) => k < 6 ? [k * 51, 255 - k * 40, k * 97 & 255] : [k, k, k]), options = { format: "webp", quality: 80 };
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
for (const { name, result, quality, before, want } of open) {
    const file = valuesOf(readFileSync(`${result}.values`));
    if (!file.kind) ({ pixels: file.pixels } = (await shown(readFileSync(result)))[0]);
    // A mistake can have another size.
    const found = file.w === want.w && file.h === want.h && compare(want, file, quality);
    writeFileSync(name, Buffer.concat([before, list(found ? [found.choice] : [])]));
}
let right = 0, expected = 0;
await each(checks, 10, async some => {
    // It ends with 1 if a result isn't right. If it stops earlier, some answers are missing.
    const { stdout } = await run(program, some.map(({ name }) => name), { maxBuffer: 1 << 26 }).catch(error => error.stdout ? error : Promise.reject(error)), lines = stdout.trim().split("\n");
    some.forEach(({ name, text, mistake, claim, known }, i) => {
        if (!lines[i]?.startsWith(name + ": ")) throw new Error(`No answer for ${name} (${text}), but: ${lines[i]}`);
        const answer = lines[i].slice(name.length + 2);
        if (mistake) {
            noticed[mistake] = (noticed[mistake] ?? 0) + 1;
            if (!new RegExp(claim).test(answer)) found.push(`${name.slice(folder.length)} (${text}): ${answer}`);
        } else if (answer === "right") right++;
        else if (known && answer === "the errors are small enough for this quality") expected++;
        else found.push(`${name.slice(folder.length)} (${text}): ${answer}`);
    });
});
for (const line of found.slice(0, Number(process.env.LINES) || 40)) console.log(line);
if (found.length) console.log(`${found.length} mistakes`);
console.log(`${checks.filter(({ mistake }) => !mistake).length} results, ${right} of them are right, and ${expected} have errors that are known. Results with a mistake: ${Object.entries(noticed).map(([name, n]) => `${n} with ${name}`).join(", ")}`);
process.exitCode = found.length ? 1 : 0;
