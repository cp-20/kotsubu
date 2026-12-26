// Are the results of the built package right? For random pictures and options, native/proofs/Judge.lean
// looks at all claims of native/proofs/Spec/Results.lean: node judge.mjs [COUNT [SEED]]
//
// The definition asks for the pictures and weights between a source and its result. They come from here:
//   - The weights are those that judge.c gets from the package's own code, for each kernel.
//   - Results without losses show what the smaller pictures are. For others, the same conversion with
//     quality 100 shows them.
//   - judge.c also makes the planes of a lossy WebP file with the encoder's own code, and judge-jpeg.c
//     does the same for JPEG files.
//   - judge-photo.c runs the reader for JPEG files and takes everything from there, and judge-video.c does
//     this for lossy WebP files which become new ones.
//   - Opaque GIF animations become brightness and colors at once, without any pixels between. Then these
//     are the smaller pictures, and judge-gif.c makes them.
//   - A lossy animation can leave out what nobody sees. The rule for that is here once more, so the pictures
//     for which its screens stand are known, too.
//   - The source can have losses, too. Then a conversion to PNG shows the pixels of its frames.
// Nobody has to believe in them. If any of them make all claims true, the result is right.
//
// If memory runs out, the package tries again in a careful way, which needs less of it and gives other
// results. Some conversions start with this one.
//
// The definition also has to notice mistakes. So the result for another picture or for other options has
// to be wrong for the first ones.
import { execFile } from "node:child_process";
import { mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism } from "node:os";
import { join } from "node:path";
import { promisify } from "node:util";
import sharp from "sharp";
import { convert as attempt } from "../../../dist/engine/core.mjs";
import { codec } from "../../../dist/engine/node.mjs";
import { convert, metadata, optimize } from "../../../dist/lite-node.mjs";
import raster from "../../../dist/wasm/raster.mjs";
import { bmpFile, chance, film, gifFile, jpegFile, movie, pngFile, readPng, recording, webpFile, webpFrames } from "./sources.mjs";

const [count = 400, seed = 1] = process.argv.slice(2).map(Number);
const build = new URL("../../../build/", import.meta.url).pathname, program = build + "native/lake/bin/judge", folder = build + "readers/judge";
const parts = await (await import(join(folder, "parts.mjs"))).default();
const random = chance(seed), { some, one } = random;
const engine = await codec("raster", raster)();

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
// What judge-photo.c or judge-video.c says about a file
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

// The planes for which the levels of a frame stand, also where it only keeps what is on the screen. A JPEG file has a `quality`,
// and a fourth plane: how far white and black samples are behind these.
async function targets({ place: [left, top, w, h], lossy, quality, file }, screen) {
    if (!lossy || left + w > screen.w || top + h > screen.h) return list([]);
    const bgra = parts._malloc(4 * w * h), alpha = parts._malloc(w * h), own = quality ? undefined : (await shown(file))[0].pixels;
    for (let y = 0; y < h; y++)
        for (let x = 0; x < w; x++) {
            const i = w * y + x, [r, g, b, a] = screen.pixels.subarray(4 * ((top + y) * screen.w + left + x));
            parts.HEAPU8.set([b, g, r, a], bgra + 4 * i);
            // What a frame only keeps is there, but nobody sees it.
            parts.HEAPU8[alpha + i] = own?.[4 * i + 3] === 0 ? 0 : a;
        }
    const first = quality ? parts._jpeg_planes(bgra, w, h, quality) : parts._planes(bgra, alpha, w, h);
    // Colors have half the size, except in JPEG files with a high quality. A side has whole squares.
    const per = quality >= 90 ? 1 : 2, side = quality ? 8 : 16;
    const sizes = [[whole(w, side), whole(h, side)], ...Array(2).fill([whole(w, 8 * per) / per, whole(h, 8 * per) / per])];
    if (quality) sizes.push(sizes[0]);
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

const table = readFileSync(new URL("../../vp8/tables.h", import.meta.url), "utf8").match(/vp8_ac_steps\[128\] = \{([^}]*)/)[1].split(",").map(Number);
const stepOf = quality => table[Math.min(127, Math.max(0, Math.floor(127 * (1 - Math.cbrt(quality < 75 ? quality / 150 : quality / 50 - 1)))))];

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
// Of brightness and colors
function leaveVideo(videos, [w, h], quality) {
    const step = stepOf(quality);
    const rules = [{ across: 8, down: 2, most: step / 4, sum: () => step / 3 }, ...Array(2).fill({ across: 4, down: 1, most: step / 8, sum: n => n * step / 32, ends: true })];
    return leaveOut(videos.map(planes => planes.map((p, i) => ({ ...p, ...rules[i] }))), w, h).map((all, k) => all.map((data, i) => ({ ...videos[k][i], data })));
}
// Of pixels: their brightness and colors with the coefficients of the code, their alpha, and the pixels themselves
const VIDEO = [[2104, 4130, 802], [-1214, -2384, 3598], [3598, -3013, -585]], ONE = 8192;
function leavePixels(screens, quality) {
    const { w, h } = screens[0], step = stepOf(quality), part = Math.floor, half = [w + 1 >> 1, h + 1 >> 1], free = { across: 8, down: 2, most: Infinity, sum: () => Infinity };
    const frames = screens.map(({ pixels }) => {
        const video = (k, x, y) => {
            const at = 4 * (Math.min(y, h - 1) * w + Math.min(x, w - 1));
            return pixels[at + 3] ? VIDEO[k].reduce((sum, n, c) => sum + n * pixels[at + c], 0) : 0;
        };
        const color = k => Int32Array.from({ length: half[0] * half[1] }, (_, i) => [0, 1, 2, 3].reduce((sum, n) => sum + video(k, 2 * (i % half[0]) + n % 2, 2 * part(i / half[0]) + (n >> 1)), 0));
        return [{ w, h, across: 8, down: 2, most: part(step / 4) * ONE, sum: () => part(step / 3) * ONE, data: Int32Array.from({ length: w * h }, (_, i) => video(0, i % w, part(i / w))) },
            ...[1, 2].map(k => ({ w: half[0], h: half[1], across: 4, down: 1, most: part(step / 8) * 4 * ONE, sum: n => part(n * step / 32) * 4 * ONE, ends: true, data: color(k) })),
            ...[3, 0, 1, 2].map(c => ({ ...free, ...c === 3 && { most: 0 }, w, h, data: Int32Array.from({ length: w * h }, (_, i) => pixels[4 * i + c]) }))];
    });
    return leaveOut(frames, w, h).map(all => ({ w, h, pixels: Buffer.from(Uint8Array.from({ length: 4 * w * h }, (_, i) => all[[4, 5, 6, 3][i % 4]][i >> 2])) }));
}

// What this means for all screens and the frames of a result, for both kernels
async function filmed(input, size, goal, to, quality) {
    const screens = await shown(input), same = size[0] === goal[0] && size[1] === goal[1];
    if (goal[0] > size[0] || goal[1] > size[1] || screens.some(({ pixels }) => pixels.some((a, i) => i % 4 === 3 && a < 255))) return [];
    return ["average", "two"].map((kernel, two) => {
        const videos = screens.map(screen => video(screen, goal, two));
        const all = list(videos.map(planes => Buffer.concat([u32(1), ...planes.map(({ w, h, data }) => plane(data, w, h))])));
        const left = leaveVideo(videos, goal, quality);
        return Buffer.concat([u32(8, 0, 1), list([]), same ? list([]) : list([reduction(kernel, size, goal, 254)]), all,
            list(to.map(({ place: [x, y, w, h], lossy }, i) => list(!lossy || !left[i] ? [] : left[i].map((plane, k) =>
                k ? cut(plane, [x >> 1, y >> 1, w + 1 >> 1, h + 1 >> 1], 8) : cut(plane, [x, y, w, h], 16))))),
            list(left.map(planes => Buffer.concat([u32(1), ...planes.map(({ w, h, data }) => plane(data, w, h))])))]);
    });
}

// Everything between a photo and its result. Photos that stay photos become
// smaller planes, and others smaller pixels.
async function photo(input, { format, quality }, { width: w, height: h }, to) {
    const all = look(input, (file, size) => parts._photo(file, size, ["webp", "png", "jpeg", "baseline-jpeg"].indexOf(format), quality, w, h, !to.some(({ lossy }) => lossy)));
    if (!all) throw new Error("The reader refuses a photo.");
    const last = all.readInt32LE(0) ? [] : [list(await Promise.all(to.filter(frame => frame.lossy).map(frame => targets(frame, { w, h, pixels: all.subarray(-4 * w * h) }))))];
    return [Buffer.concat([all.subarray(4), ...last, list([])])];
}

// Everything between a source and its result, once for each kernel
async function between({ input, size, turned, options, convert }, result) {
    const [w, h] = size;
    const goal = turned ? [result.height, result.width] : [result.width, result.height];
    // Pixels of a file without losses are in the file, so nothing has to say what they are.
    const from = input[0] === 82 ? webpFrames(input, w, h) : [];
    const to = result.format === "webp" ? webpFrames(Buffer.from(result.data), result.width, result.height)
        : result.format === "jpeg" ? [{ place: [0, 0, result.width, result.height], lossy: true, quality: options.quality }] : [];
    // A wrong result can be larger than its source. The reader never has to make such a picture.
    const larger = goal[0] > w || goal[1] > h, own = turned ? { width: h, height: w } : { width: w, height: h };
    if (input[0] === 255) return photo(input, options, larger ? own : result, to);
    const planes = from[0]?.lossy && to[0]?.lossy && result.format === "webp" && look(input, (file, size) => parts._video(file, size, result.width, result.height));
    if (planes) return [Buffer.concat([planes, list([])])];
    const frames = from.some(frame => frame.lossy) ? await Promise.all(from.map(async ({ file, lossy }) => lossy ? picture((await shown(file))[0]) : u32(0, 0))) : [];
    const screens = to.some(frame => frame.lossy) ? await shown((await convert(input, { ...options, format: "webp", quality: 100 })).data) : [];
    const all = pictures => list(pictures.map(screen => Buffer.concat([u32(0), picture(screen)])));
    const aims = async pictures => list(pictures.length ? await Promise.all(to.map((frame, i) => targets(frame, pictures[i] ?? pictures[0]))) : []);
    const ways = [Buffer.concat([await aims(screens), list([])])], quality = options.quality ?? 80;
    if (result.frames > 1 && screens.length && quality < 100) {
        const left = leavePixels(screens, quality);
        ways.push(Buffer.concat([await aims(left), all(left)]));
    }
    const some = reductions(size, goal, result.frames > 1).flatMap(weights => ways.map(way => Buffer.concat([u32(8, 0, 1), list(frames), weights, all(screens), way])));
    return input[0] === 71 && result.frames > 1 && screens.length && quality < 100 ? [...await filmed(input, size, goal, to, quality), ...some] : some;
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
async function complete({ kind, m, options, careful, own }) {
    const input = await files[kind](m, own), way = careful ? carefully : convert;
    return { input, size: [m.w, m.h], turned: m.orientation > 4, options, convert: way, result: await way(input, options) };
}

/* ---- Mistakes ---- */

// Another job, whose result isn't right for the first one, and a claim that says so. There is none if the
// first one has nothing to change.
const still = "each sample is right|the frames have the pixels of the file|the result has weighted means of the pixels|the levels|each level is right|its planes|a lossless result|what stays|a frame hides|a lossy result keeps alpha";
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
    "another quality": ["the steps are those of the quality", job => job.options.quality < 80 && { ...job, options: { ...job.options, quality: job.options.quality + 10 } }],
    "another format": ["the format is the one that was asked for", job => ({ ...job, options: { ...job.options, format:
        { webp: "png", png: "webp", jpeg: "baseline-jpeg", "baseline-jpeg": "jpeg" }[job.options.format] } })],
};

/* ---- What the definition says ---- */

rmSync(join(folder, "jobs"), { recursive: true, force: true });
mkdirSync(join(folder, "jobs"));
// The files for a job with a result, and with all evidence that anybody could have for it
let next = 0;
function write({ input, options: { format, quality, width = 0, height = 0 } }, result, ways) {
    const name = join(folder, "jobs", String(next++));
    writeFileSync(`${name}.source`, input);
    writeFileSync(`${name}.result`, result.data);
    ways.forEach((way, i) => writeFileSync(`${name}.${i}`, way));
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
for (let i = 0; i < count; i++) {
    const job = describe(), { result, ...done } = await complete(job), text = `${job.kind}, ${job.careful ? "carefully, " : ""}${JSON.stringify(job.options)}`;
    const ways = await between(done, result);
    checks.push({ name: write(done, result, ways), text });
    if (!job.careful && !await agree(job, done, result)) found.push(`${checks.at(-1).name.slice(folder.length)} (${text}): metadata() or optimize() don't agree`);
    const [mistake, [claim, change]] = one(Object.entries(mistakes)), other = change(job, result);
    if (!other) continue;
    const wrong = await complete(other);
    if (Buffer.from(wrong.result.data).equals(result.data)) continue;
    checks.push({ name: write(done, wrong.result, [...await between(done, wrong.result), ...await between(wrong, wrong.result)]), text: `${text}, ${mistake}`, mistake, claim });
}

const run = promisify(execFile), noticed = {};
let at = 0, right = 0;
await Promise.all(Array.from({ length: Math.max(1, Number(process.env.CPUS) || availableParallelism()) }, async () => {
    while (at < checks.length) {
        const some = checks.slice(at, at += 10);
        // It ends with 1 if a result isn't right. If it stops earlier, some answers are missing.
        const { stdout } = await run(program, some.map(({ name }) => name), { maxBuffer: 1 << 26 }).catch(error => error.stdout ? error : Promise.reject(error)), lines = stdout.trim().split("\n");
        some.forEach(({ name, text, mistake, claim }, i) => {
            if (!lines[i]?.startsWith(name + ": ")) throw new Error(`No answer for ${name} (${text}), but: ${lines[i]}`);
            const answer = lines[i].slice(name.length + 2);
            if (mistake) {
                noticed[mistake] = (noticed[mistake] ?? 0) + 1;
                if (!new RegExp(claim).test(answer)) found.push(`${name.slice(folder.length)} (${text}): ${answer}`);
            } else if (answer === "right") right++;
            else found.push(`${name.slice(folder.length)} (${text}): ${answer}`);
        });
    }
}));
for (const line of found.slice(0, 40)) console.log(line);
console.log(`${count} results, ${right} of them are right. Results with a mistake: ${Object.entries(noticed).map(([name, n]) => `${n} with ${name}`).join(", ")}`);
process.exitCode = found.length ? 1 : 0;
