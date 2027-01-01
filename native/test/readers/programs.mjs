// What programs say about image files, to compare them: the definitions in native/proofs/Spec, the built
// package, ffmpeg, and sharp (libvips with libnsgif, libwebp, libpng, ...)
import { execFile, spawn } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism, tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { promisify } from "node:util";
import sharp from "sharp";
import { convert, metadata } from "../../../dist/node.mjs";
import { many, member, parts, readPng } from "./sources.mjs";

const show = new URL("../../../build/native/lake/bin/show", import.meta.url).pathname;

// Give a function the names of files with this content, in a folder which is gone afterwards.
async function named(files, run) {
    const folder = mkdtempSync(join(tmpdir(), "kotsubu-"));
    try {
        return await run(files.map((data, i) => {
            const name = join(folder, String(i));
            writeFileSync(name, data);
            return name;
        }));
    } finally {
        rmSync(folder, { recursive: true });
    }
}

// Do this for all members of a list, several at the same time
export async function each(list, run) {
    const results = [], count = Math.min(8, Number(process.env.CPUS) || availableParallelism());
    const start = i => {
        const now = { waited: member.getStore()?.waited }, result = member.run(now, () => run(list[i], i));
        now.waited = true;
        return result;
    };
    let next = 0;
    await Promise.all(Array.from({ length: count }, async () => {
        for (let i; (i = next++) < list.length;) results[i] = await start(i);
    }));
    return results;
}

/* ---- The definitions ---- */

// What the definitions say about each file: a movie, or why there is none (native/proofs/Show.lean)
export async function defined(files, ...options) {
    return (await each(parts(files, 50), some => named(some, async names => {
        const { stdout } = await promisify(execFile)(show, [...options, ...names], { encoding: "utf8", maxBuffer: 1 << 29 });
        return stdout.trim().split("\n").map(line => JSON.parse(line));
    }))).flat();
}
// Does every program for our contract read these files (`Request.sure`)?
export const sure = files => defined(files, "--sure");
// How many pixels do all frames count with, before and after a reduction to two thirds?
export const counts = files => defined(files, "--counts");
export const reason = movie => movie.damaged ?? movie.unsupported ?? movie.undefined;

// Exact numbers can be texts like "255/2".
export const exact = n => typeof n === "number" ? n : n.split("/").reduce((a, b) => a / b);

// The pixels of a step as red, green, blue and alpha from 0 to 255, where colors are multiplied with alpha
export const light = step => parts(step.pixels.pixels.map(exact), 4);

/* ---- Our package ---- */

// With KEEP=FOLDER, the files stay there for native/test/passes.mjs.
const asked = (files, run) => each(files, file => {
    if (process.env.KEEP) writeFileSync(join(process.env.KEEP, createHash("sha256").update(file).digest("hex").slice(0, 16)), file);
    return run(file).catch(error => {
        if (!error.code) throw error;
        return { error: error.code };
    });
});

// A PNG file for each file, or { error } with its code
export const oursAsPng = (files, options) => asked(files, async file => Buffer.from((await convert(file, { format: "png", ...options })).data));

// The same as pixels: { w, h, pixels }, or { error }
export const ours = async (files, options) => (await oursAsPng(files, options)).map(file => file.error ? file : readPng(file)[0]);

// The same for all pictures of an animation, as a WebP file that sharp reads: { w, h, screens, times, plays, frames, file }.
// `frames` is what the package says.
export const oursMoving = files => asked(files, async file => {
    const { data, frames } = await convert(file, { format: "webp", quality: 100 });
    return { ...await screens(Buffer.from(data)), frames, file: Buffer.from(data) };
});

// Why our package may refuse a file of an unsupported kind (`Request.Reason` in Contract.lean). If a file is
// damaged, it can give any reason.
export const reasons = ["UNSUPPORTED_FORMAT", "LIMIT_EXCEEDED"];

/* ---- ffmpeg ---- */

// Returns the messages, and whether ffmpeg stops without an error.
const answer = options => new Promise((resolve, reject) => {
    const process = spawn("ffmpeg", ["-hide_banner", "-nostdin", "-threads", "1", ...options], { stdio: ["ignore", "ignore", "pipe"] });
    let text = "";
    process.stderr.setEncoding("latin1").on("data", more => { text += more; });
    process.on("error", reject).on("close", code => resolve({ text, good: !code }));
});

// The same, but null for an error
const run = async options => {
    const { text, good } = await answer(["-v", "error", ...options]);
    return good ? text : null;
};

// Pixels with samples up to `most` as red, green, blue and alpha from 0 to 255. Samples with 16 bits become fractions.
function colored(data, count, n, most) {
    const value = i => (most > 255 ? data.readUInt16BE(2 * i) : data[i]) * 255 / most;
    return many(count, i => {
        const [r, g, b] = [0, 1, 2].map(j => value(n * i + (n > 2 && j)));
        return [r, g, b, n % 2 ? 255 : value(n * (i + 1) - 1)];
    }).flat();
}

// The sizes and the pixels of images with the simple header of PAM, one behind the other
function readPam(file) {
    const pictures = [];
    for (let at = 0; at < file.length;) {
        const start = file.indexOf("ENDHDR\n", at) + 7, header = file.toString("latin1", at, start);
        const [w, h, n, most] = ["WIDTH", "HEIGHT", "DEPTH", "MAXVAL"].map(name => Number(header.match(`${name} (\\d+)`)?.[1]));
        at = start + w * h * n * (most > 255 ? 2 : 1);
        if (start < 7 || !(at <= file.length)) return null;
        const data = file.subarray(start, at);
        pictures.push({ w, h, pixels: n === 4 && most === 255 ? data : colored(data, w * h, n, most) });
    }
    return pictures.length ? pictures : null;
}

// All pictures of each file as RGBA, or null for an error. It takes long to start ffmpeg, so it reads many files
// at once. If that fails, it reads each half on its own. With `strict`, every message is an error. `keep` says which files
// keep their own kind of samples, so that nothing gets lost.
export async function ffmpeg(files, demuxer, strict = false, keep = () => false) {
    const read = async some => {
        const found = await named(some, async names => {
            // Some frames of animations don't last, so their times are only numbers here.
            const text = await run([...names.flatMap(name => ["-f", demuxer, "-i", name]), ...names.flatMap((name, i) =>
                ["-map", `${i}:v`, "-vf", "setpts=N", "-fps_mode", "passthrough", "-c:v", "pam", ...keep(some[i]) ? [] : ["-pix_fmt", "rgba"], "-f", "image2pipe", `${name}.pam`])]);
            return text === null || strict && text ? null : names.map(name => readPam(readFileSync(`${name}.pam`)));
        });
        const half = some.length >> 1;
        return found ?? (half ? [...await read(some.slice(0, half)), ...await read(some.slice(half))] : [null]);
    };
    return (await each(parts(files, 16), read)).flat();
}

// The same for files which only have one picture, all of them with a single process: only the pixels, or null for an error.
// ffmpeg numbers its pictures like the files. But if it finds a fault after it has a picture, for example in its
// alpha, it writes that picture anyway, with the number behind the last good one. So there are two more files in front of
// each file: a good one, and one that nobody can read, whose number catches such pictures.
export async function ffmpegStills(files, good, codec, { filter = "null", layout = "rgba" } = {}) {
    if (!files.length) return [];
    return named(files.flatMap(file => [good, Buffer.from("none"), file]), async names => {
        const folder = dirname(names[0]), start = ["-f", "image2", "-framerate", "1", "-start_number", "0"];
        await run([...start, "-c:v", codec, "-i", join(folder, "%d"), "-noautoscale", "-fps_mode", "passthrough", "-vf", filter, "-pix_fmt", layout,
            "-c:v", "rawvideo", "-f", "image2", "-frame_pts", "1", join(folder, "%d.raw")]);
        return files.map((_, i) => `${names[3 * i + 2]}.raw`).map(name => existsSync(name) ? readFileSync(name) : null);
    });
}

// The first pictures of each file in the format that the decoder of ffmpeg gives them: { kind, planes }, or { fault }. This is the
// first message that matches `faults`, or any if ffmpeg stops. It checks sums that files have.
export async function ffmpegPlanes(files, demuxer, faults, count = 1) {
    const read = async some => {
        const { found, fault } = await named(some, async names => {
            const { text, good } = await answer([...names.flatMap(name => ["-noautorotate", "-err_detect", "crccheck", "-f", demuxer, "-i", name]),
                ...names.flatMap((name, i) => ["-map", `${i}:v:0`, "-frames:v", String(count), "-f", "rawvideo", `${name}.raw`])]);
            const fault = text.match(faults)?.[0] ?? (good ? null : text.trim().split("\n").at(-1)), kinds = [...text.matchAll(/^Output #[^]*?Video: rawvideo.*?, (\w+)/gm)];
            return { fault, found: fault === null && names.map((name, i) => {
                // Samples with more than 8 bits take two bytes.
                const kind = kinds[i][1], planes = readFileSync(`${name}.raw`);
                return { kind, planes: kind.endsWith("le") ? new Uint16Array(new Uint8Array(planes).buffer) : planes };
            }) };
        });
        const half = some.length >> 1;
        return found || (half ? [...await read(some.slice(0, half)), ...await read(some.slice(half))] : [{ fault }]);
    };
    return (await each(parts(files, 16), read)).flat();
}

// Animations whose alpha is a stream of its own: { screens, times } with RGBA and milliseconds, or null for an error
export const ffmpegMovies = (files, demuxer) => each(files, file => named([file], async ([name]) => {
    const start = ["-f", demuxer, "-i", name], { text, good } = await answer([...start, "-map", "0:0", "-c", "copy", "-f", "framecrc", `${name}.times`]);
    if (!good) return null;
    const lines = readFileSync(`${name}.times`, "utf8"), [, a, b] = lines.match(/^#tb 0: (\d+)\/(\d+)$/m).map(Number), times = [...lines.matchAll(/^0,.*?,.*?, *(\d+),/gm)].map(([, n]) => n * 1000 * a / b);
    const streams = text.includes("Stream #0:1") ? ["-filter_complex", "[0:0][0:1]alphamerge"] : ["-map", "0:0"];
    const pictures = await run([...start, ...streams, "-fps_mode", "passthrough", "-pix_fmt", "rgba", "-c:v", "pam", "-f", "image2pipe", `${name}.pam`]) === null ? null : readPam(readFileSync(`${name}.pam`));
    return pictures && { screens: pictures.map(({ pixels }) => pixels), times };
}));

// A file with these pixels (3 bytes for each), from one of the encoders of ffmpeg. The rate is in pictures per second.
export async function encoded({ w, h, rgb, rate = "10" }, encoder, layout, muxer = "image2pipe", options = []) {
    return named([rgb], async ([name]) => {
        const { text, good } = await answer(["-v", "error", "-f", "rawvideo", "-pix_fmt", "rgb24", "-s", `${w}x${h}`, "-r", rate, "-i", name, "-pix_fmt", layout, "-c:v", encoder, ...options, "-f", muxer, `${name}.out`]);
        if (!good) throw new Error(`ffmpeg can't write ${encoder} with ${layout}, ${w} × ${h}, ${options.join(" ")}: ${text}`);
        return readFileSync(`${name}.out`);
    });
}

/* ---- sharp ---- */

// What a file shows after each of its frames, as RGBA. The times are in milliseconds. Only still pictures have 16 bits.
async function screens(file, animated = true) {
    const image = sharp(file, { animated }).ensureAlpha(), { pages: all = 1, delay = [], loop, depth, space } = await image.metadata(), pages = animated ? all : 1, deep = depth === "ushort";
    const { data, info: { width: w, height, channels } } = await (deep ? image.toColourspace(space).raw({ depth }) : image.raw()).toBuffer({ resolveWithObject: true }), h = height / pages;
    const pixels = deep ? colored(data.swap16(), w * h, channels, 65535) : data;
    return { w, h, screens: many(pages, i => pixels.slice(4 * w * h * i, 4 * w * h * (i + 1))), times: delay, plays: loop };
}

// This for each file, or null for an error. Without `animated`, only the first picture counts.
export const bySharp = (files, { animated } = {}) => each(files, file => screens(file, animated).catch(() => null));

// The color profile of a file, or null
export const profileOf = file => sharp(file, { animated: true }).metadata().then(({ icc }) => icc ?? null, () => null);

// Files are the same if they have the same visible pixels.
export function alike(a, b) {
    return a.length === b.length && a.every((screen, i) => screen.length === b[i].length && screen.every((v, j) => v === b[i][j] || !screen[j | 3] && !b[i][j | 3]));
}

/* ---- Comparisons ---- */

// With KEEP=FOLDER, the files that aren't right end up there.
const failures = new Map();
export function check(holds, what, data = Buffer.alloc(0)) {
    if (holds) return;
    const kind = what.slice(0, 70), n = (failures.get(kind) ?? 0) + 1;
    failures.set(kind, n);
    if (failures.size > 8 || n > 3) return;
    console.log(`WRONG: ${what} ${data.length < 400 ? data.toString("hex") : `${data.length} bytes`}`);
    if (process.env.KEEP) writeFileSync(join(process.env.KEEP, `${failures.size}-${n}`), data);
}
export function finish() {
    for (const [what, n] of failures) console.log(`${n} times wrong: ${what}`);
    if (!failures.size) console.log("everything is right");
    process.exitCode = failures.size ? 1 : 0;
}

// The largest differences between a found picture and the exact light of a definition, for alpha and for colors before
// these are multiplied with it: first where the exact value is a whole number, and then where it isn't. Or null if this
// is something else.
export function distances(found, { w, h, pixels }) {
    if (found?.w !== w || found.h !== h) return null;
    let whole = 0, between = 0;
    pixels.forEach((light, i) => {
        const alpha = light[3];
        for (let j = 0; j < 4; j++) {
            // Nobody sees the color of a transparent pixel.
            if (j < 3 && !found.pixels[4 * i + 3]) continue;
            const value = j < 3 ? light[j] * 255 / (alpha || 1) : alpha, far = Math.abs(found.pixels[4 * i + j] - value);
            if (Math.abs(value - Math.round(value)) < 1e-6) whole = Math.max(whole, far);
            else between = Math.max(between, far);
        }
    });
    return { whole, between };
}

// Are all numbers exact, or one of the two nearest ones if there are bits for more levels? Our package has to choose the
// nearest one, which is at most 1 / 2 away.
export const nearest = 0.5 + 1e-6;
export function right(found, picture, most = 1 - 1e-6) {
    const far = distances(found, picture);
    return !!far && far.whole < 1e-6 && far.between < most;
}

// The colors multiplied with alpha, as in the definitions. If only alpha counts, all colors are black.
export const lights = (pixels, black) => parts([...pixels], 4).map(([r, g, b, a]) => black ? [0, 0, 0, a] : [r * a / 255, g * a / 255, b * a / 255, a]);

// How samples stand for light: which ones are black and white, which one is no color, and how much a step of a color counts,
// where white has 255
export function levels(bits, wide) {
    const k = 2 ** (bits - 8), most = 2 ** bits - 1;
    return { black: wide ? 0 : 16 * k, white: wide ? most : 235 * k, none: 128 * k, step: 255 / (wide ? most : 224 * k) };
}

// The light of a picture whose planes follow each other. These are green, blue and red (matrix 0), or the brightness and two colors
// for `across` × `down` pixels, if there are any. With `smooth`, colors change between the middles of such groups, or with `left`
// from the first pixel of each group to the next one.
export function fromPlanes(samples, w, h, { across, down, matrix, smooth, left }, { black, white, none, step }) {
    const clamp = value => Math.min(255, Math.max(0, value)), value = i => (samples[i] - black) * 255 / (white - black);
    if (!matrix) return many(w * h, i => [...[2, 0, 1].map(plane => clamp(value(w * h * plane + i))), 255]);
    const [kr, kb] = { 1: [0.2126, 0.0722], 6: [0.299, 0.114], 9: [0.2627, 0.0593] }[matrix], columns = Math.ceil(w / across), rows = Math.ceil(h / down);
    // The colors that a pixel gets, and how much of them
    const sources = (i, times, n) => smooth && times === 2 ? [[i >> 1, 3 / 4], [Math.min(n - 1, Math.max(0, (i >> 1) + (i % 2 ? 1 : -1))), 1 / 4]] : [[Math.floor(i / times), 1]];
    const fromLeft = x => x % 2 ? [[x >> 1, 1 / 2], [Math.min(columns - 1, (x >> 1) + 1), 1 / 2]] : [[x >> 1, 1]];
    const xs = many(w, x => left ? fromLeft(x) : sources(x, across, columns)), ys = many(h, y => sources(y, down, rows));
    return many(w * h, i => {
        const y = value(i), [cb, cr] = [0, 1].map(plane => {
            let sum = 0;
            if (across) for (const [row, a] of ys[Math.floor(i / w)]) for (const [column, b] of xs[i % w])
                sum += a * b * (samples[w * h + columns * (rows * plane + row) + column] - none);
            return sum * step;
        });
        const r = y + 2 * (1 - kr) * cr, b = y + 2 * (1 - kb) * cb;
        return [...[r, (y - kr * r - kb * b) / (1 - kr - kb), b].map(clamp), 255];
    });
}

// Compare what programs show with the known light of still pictures, for formats without a definition. Each file has its size, its
// orientation, and how far colors may be away. `without` names the programs that don't know this kind of file, or read it in
// their own way. `others` are functions that read lists of files.
export async function compare(what, files, others = {}) {
    const all = files.map(({ file }) => file), far = {}, programs = { "our package": await ours(all) };
    for (const [name, read] of Object.entries(others)) programs[name] = await read(all);
    for (const [i, { file, kind, w, h, known, format, orientation = 1, most = nearest, without = [] }] of files.entries()) {
        const [across, down] = orientation > 4 ? [h, w] : [w, h], about = await metadata(file).catch(({ code }) => ({ format: code }));
        check(about.format === format && about.frames === 1 && about.originalWidth === across && about.originalHeight === down, `our package says something else about a file: ${kind}`, file);
        for (const [name, found] of Object.entries(programs)) if (!without.includes(name)) {
            // Only our package turns pictures.
            const { whole, between } = distances(found[i], name === "our package" ? { w: across, h: down, pixels: turned(known, w, h, orientation) } : { w, h, pixels: known }) ?? { whole: 256, between: 256 };
            far[name] = [Math.max(far[name]?.[0] ?? 0, whole, between), (far[name]?.[1] ?? 0) + 1];
            check(whole < (most > nearest ? most : 1e-6) && between < most, `${name} shows something else: ${kind}: ${found[i]?.error ?? Math.max(whole, between)}`, file);
        }
    }
    console.log(`${files.length} ${what}. The farthest colors: ${Object.entries(far).map(([name, [n, files]]) => `${n.toFixed(2)} for ${files} of ${name}`).join(", ")}`);
}

// Do two screens look the same in front of black, and in front of white?
export function near(a, b, tolerance = 1e-6) {
    return a.length === b.length && a.every((p, i) => {
        const [r, g, blue, alpha] = p.map((v, j) => b[i][j] - v);
        return [r, g, blue].every(v => Math.abs(v) <= tolerance && Math.abs(v - alpha) <= tolerance);
    });
}

// A screen as it's meant to be seen
export function turned(screen, w, h, orientation) {
    if (orientation < 2) return screen;
    const swap = orientation > 4, [across, down] = swap ? [h, w] : [w, h];
    return many(w * h, i => {
        const x = i % across, y = Math.floor(i / across), [left, top] = swap ? [y, x] : [x, y];
        return screen[([2, 3, 7, 8].includes(orientation) ? w - 1 - left : left) + w * ([3, 4, 6, 7].includes(orientation) ? h - 1 - top : top)];
    });
}

// The profile that sharp gives to each file with an orientation. It says the same as sRGB.
const srgb = await profileOf(await sharp({ create: { width: 1, height: 1, channels: 3, background: "red" } }).withMetadata().png().toBuffer());
// Which profiles a result can keep (fitsProfile in Spec/Files.lean). Of those that aren't needed, no other one than that of sharp is in files for this.
export const usable = profile => {
    const p = Buffer.from(profile ?? []);
    return !p.equals(srgb) && p.length >= 132 && p.length <= 2 ** 18 && p.readUInt32BE() === p.length && p.toString("latin1", 16, 20) === "RGB " &&
        p.toString("latin1", 36, 40) === "acsp" && 132 + 12 * p.readUInt32BE(128) <= p.length && (p[8] < 4 || p.length % 4 === 0) ? p : null;
};

// How many files of each kind there are, and how many of them each program reads
export function table(kinds, readers) {
    const count = new Map();
    for (const kind of kinds) count.set(kind, (count.get(kind) ?? 0) + 1);
    for (const [kind, n] of [...count].sort((a, b) => b[1] - a[1]))
        console.log(`  ${String(n).padStart(4)} ${kind}: ${Object.entries(readers).map(([name, found]) => `${name} ${found.filter((picture, i) => kinds[i] === kind && picture?.w).length}`).join(", ")}`);
}
