// Lossy WebP files from random photos: node photos.mjs [COUNT [SEED [FIRST]]], or SECONDS=60
//
// Photos in JPEG and lossy WebP files stay planes of brightness and colors on their way into a lossy WebP file, and their
// steps are coarser than for other pictures (vp8_tune_photo). Only very strong colors make the package take the pixels instead. Each result
// here has to have the right steps, and has to be right by the definition of native/proofs/Spec/Loss.lean. loss.mjs looks for a way to compare it with one of two sources:
//   - the planes of the file, which FFmpeg reads and `smaller` makes smaller (LossPlanes.lean): without any code of ours
//   - the pixels of our PNG result
// It calculates with floating point numbers, and native/proofs/Judge.lean doesn't check it here. That allows larger pictures than in judge.mjs.
//
// The scenes are like photos, or like what is hard for coarse steps: nearly empty pages, slopes, dark shadows and strong colors.
// OLD=FOLDER, the package of another version, also says if a refused result was right there, whatever its steps are. More of them go behind a colon. WRONG=1 makes dark sources brighter and all others darker by one level more than what a mean
// may be off by at that quality, and then every result has to be refused.
import { execFileSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { pathToFileURL } from "node:url";
import sharp from "sharp";
import { compare } from "./loss.mjs";
import { ownChance } from "./sources.mjs";
import { meanSteps, waveSteps } from "./writers/vp8.mjs";
import { wide } from "../wide.mjs";

const [count = 16, seed = 1, first = 0] = process.argv.slice(2).map(Number), seconds = Number(process.env.SECONDS) || Infinity, wrong = (quality, { scene }) => process.env.WRONG ? (2 + Math.max(0.5, (100 - quality) / 10)) * (scene === "dark" ? 1 : -1) : 0;
const load = async folder => (await import(pathToFileURL(resolve(folder, "node.mjs")))).convert;
const convert = wide(await load(process.env.DIST ?? new URL("../../../dist", import.meta.url).pathname)), olds = process.env.OLD ? await Promise.all(process.env.OLD.split(":").map(load)) : [];
const temp = mkdtempSync(join(tmpdir(), "kotsubu-photos-"));
const within = (v, low, high) => Math.min(high, Math.max(low, v));

/* ---- Scenes ---- */

/** Smooth random values from -1 to 1 for each pixel, with one new value for each `size` pixels */
function hills({ some }, w, h, size) {
    const across = Math.ceil(w / size) + 2, dots = Float32Array.from({ length: across * (Math.ceil(h / size) + 2) }, () => some(2001) / 1000 - 1), out = new Float32Array(w * h), ease = t => t * t * (3 - 2 * t);
    for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
        const i = Math.floor(x / size), j = Math.floor(y / size), a = ease(x / size - i), b = ease(y / size - j), at = j * across + i;
        out[y * w + x] = (dots[at] * (1 - a) + dots[at + 1] * a) * (1 - b) + (dots[at + across] * (1 - a) + dots[at + across + 1] * a) * b;
    }
    return out;
}

const color = ({ some }, far) => { const middle = 40 + some(176); return [0, 1, 2].map(() => within(middle + some(2 * far + 1) - far, 0, 255)); };

/** Each scene gives red, green and blue of a pixel. All of them get some noise of a camera afterwards. */
const scenes = {
    // Things in front of a background, with structure of several sizes
    photo(random, w, h) {
        const { some, one } = random, sizes = [Math.max(w, h) / 3, 40, 12, 4].map(size => Math.max(2, Math.round(size))), layers = sizes.map(size => hills(random, w, h, size)), rough = one([4, 12, 30]);
        const tint = hills(random, w, h, Math.max(8, w >> 2)), ground = color(random, 40), things = Array.from({ length: 2 + some(6) }, () => ({ x: some(w), y: some(h), a: 4 + some(w >> 1), b: 4 + some(h >> 1), rgb: color(random, 70), round: some(3) }));
        return (x, y) => {
            const i = y * w + x, thing = things.findLast(t => t.round ? ((x - t.x) / t.a) ** 2 + ((y - t.y) / t.b) ** 2 < 1 : Math.abs(x - t.x) < t.a && Math.abs(y - t.y) < t.b), rgb = thing?.rgb ?? ground;
            const light = 35 * layers[0][i] + 1.5 * rough * layers[1][i] + rough * (layers[2][i] + layers[3][i]);
            return rgb.map((v, k) => v + light + 12 * (k - 1) * tint[i]);
        };
    },
    // A page with a few faint lines of text and stains
    empty(random, w, h) {
        const { some } = random, paper = 225 + some(31), warm = some(12), ink = 40 + some(170), stains = hills(random, w, h, 30), line = 9 + some(20), dense = some(5);
        return (x, y) => {
            const text = Math.floor(y / line) % 5 < dense && y % line < line / 2 && Math.imul(x >> 1, 0x9e3779b1) >>> 29 < 3 && x % (7 * line) > line;
            return [0, 1, 2].map(k => text ? ink : paper - warm * k / 2 + 2 * stains[y * w + x]);
        };
    },
    // A sky: colors change slowly, in any direction, and maybe a roof in front of it
    slope(random, w, h) {
        const { some } = random, from = color(random, 50), to = from.map(v => v + some(101) - 50), angle = some(628) / 100, [c, s] = [Math.cos(angle), Math.sin(angle)], far = Math.abs(c) * w + Math.abs(s) * h, bent = some(2), roof = some(3) ? h : h - some(h >> 1);
        return (x, y) => {
            const t = ((x - w / 2) * c + (y - h / 2) * s) / far + 0.5, part = bent ? t * t : t;
            return y > roof + (x % 60 < 30 ? x % 60 : 60 - x % 60) / 3 ? [60, 45, 40] : from.map((v, k) => v + (to[k] - v) * part);
        };
    },
    // Little light, with weak structure and stripes in the shadow
    dark(random, w, h) {
        const { some } = random, base = 2 + some(30), wide = 3 + some(20), weak = 1 + some(6), layer = hills(random, w, h, 25), fine = hills(random, w, h, 5), lamp = some(3) ? null : [some(w), some(h), 5 + some(40)];
        return (x, y) => {
            const light = lamp ? 200 * Math.exp(-((x - lamp[0]) ** 2 + (y - lamp[1]) ** 2) / lamp[2] ** 2) : 0, v = base + 10 * layer[y * w + x] + 4 * fine[y * w + x] + (Math.floor((x + y / 3) / wide) % 2 ? weak : 0);
            return [v + light, v + 0.9 * light, v * 1.1 + 0.6 * light];
        };
    },
    // Flowers and toys: areas with nearly full colors
    strong(random, w, h) {
        const { some, one } = random, size = 6 + some(60), dots = hills(random, w, h, size), more = hills(random, w, h, size + 9), all = Array.from({ length: 4 }, () => [0, 1, 2].map(() => one([5, 30, 120, 220, 250]))), fine = hills(random, w, h, 6);
        return (x, y) => { const i = y * w + x; return all[(dots[i] > 0 ? 1 : 0) + (more[i] > 0.1 ? 2 : 0)].map(v => v + 15 * fine[i]); };
    },
};

/** A photo as a file, and how to convert it */
async function example(number) {
    const random = ownChance(seed, number), { some, one } = random, scene = one(["photo", "photo", "photo", "empty", "slope", "slope", "dark", "dark", "strong"]);
    // Most results are as large as on websites, some are tiny, and a few are large.
    const side = () => { const kind = some(20); return kind < 5 ? 1 + some(48) : kind < 19 ? 50 + some(230) : 400 + some(400); }, w = side(), h = within(Math.round(w * (50 + some(120)) / 100), 1, 900), larger = one([1, 1, 1.5, 2, 3.3]);
    const sw = Math.round(w * larger), sh = Math.round(h * larger), rgb = scenes[scene](random, sw, sh), noise = one([0, 0, 1, 3, 8]), pixels = Buffer.alloc(3 * sw * sh);
    for (let y = 0, at = 0; y < sh; y++) for (let x = 0; x < sw; x++) for (const v of rgb(x, y)) pixels[at++] = within(Math.round(v + (noise && (some(2 * noise + 1) + some(2 * noise + 1)) / 2 - noise)), 0, 255);
    const kind = one(["jpeg", "jpeg", "jpeg", "jpeg", "jpeg", "webp", "webp"]), sampling = one(["4:2:0", "4:2:0", "4:4:4"]), quality = 40 + some(60), image = sharp(pixels, { raw: { width: sw, height: sh, channels: 3 } });
    const gray = kind === "jpeg" && !some(12), file = await (kind === "jpeg" ? (gray ? image.toColourspace("b-w") : image).jpeg({ quality, chromaSubsampling: sampling, progressive: !some(3) }) : image.webp({ quality, effort: 1 })).toBuffer();
    const options = { format: "webp", quality: 30 + some(70), effort: one(["balanced", "balanced", "fast", "small"]), colors: one(["auto", "auto", "simple", "fine"]), ...larger > 1 && { width: w } };
    return { scene, kind, gray, sampling, sw, sh, file, options, text: `${number}: ${scene}, ${kind} of ${sw} × ${sh}${gray ? ", gray" : kind === "jpeg" ? " " + sampling : ""}, quality ${quality}, as ${JSON.stringify(options)}` };
}

/* ---- The planes of the source ---- */

const ffmpeg = (options, name) => execFileSync("ffmpeg", ["-v", "error", "-threads", "1", ...options, "-i", name, "-frames:v", "1", "-f", "rawvideo", "-"], { maxBuffer: 1 << 28 });
/** Lossy WebP files have fewer levels: brightness from 16 to 235, colors from 16 to 240 */
const fromVideo = (data, brightness) => Float64Array.from(data, v => brightness ? (v - 16) * 255 / 219 : 128 + (v - 128) * 255 / 224);

/** `less`: a JPEG file with 8 / 2^less samples in each direction of a square. Each plane says how many of its samples the picture covers. */
function planesIn({ kind, gray, sampling, sw, sh }, name, less) {
    const n = 1 << less, half = kind === "webp" || sampling === "4:2:0" ? 2 : 1, up = (size, by) => Math.ceil(size / by), W = up(sw, n), H = up(sh, n), data = ffmpeg(less ? ["-lowres", String(less)] : ["-flags", "bitexact"], name);
    const sizes = [[W, H, 1], ...gray ? [] : [1, 2].map(() => [up(W, half), up(H, half), half])];
    if (data.length !== sizes.reduce((sum, [w, h]) => sum + w * h, 0)) throw new Error(`FFmpeg gives ${data.length} bytes`);
    let at = 0;
    return sizes.map(([w, h, by], i) => { const plane = data.subarray(at, at += w * h); return { w, h, across: sw / n / by, down: sh / n / by, data: kind === "webp" ? fromVideo(plane, !i) : plane }; });
}

const wave = x => x === 0 ? 1 : Math.sin(Math.PI * x) / (Math.PI * x);
/** Grid.reduced in LossPlanes.lean: Lanczos with three lobes, with a value for each `per` pixels */
function smaller({ w, h, across, down, data }, columns, rows, per) {
    const axis = (samples, extent, pixels) => {
        const step = per * extent / pixels, wide = Math.max(1, step);
        return Array.from({ length: Math.ceil(pixels / per) }, (_, i) => {
            const middle = (i + 0.5) * step, from = Math.max(0, Math.floor(middle - 3 * wide)), list = [];
            for (let j = from; j < samples && j < middle + 3 * wide; j++) { const x = (j + 0.5 - middle) / wide; list.push(Math.abs(x) < 3 ? wave(x) * wave(x / 3) : 0); }
            const all = list.reduce((a, b) => a + b, 0);
            return [from, list.map(v => v / all)];
        });
    };
    const X = axis(w, across, columns), Y = axis(h, down, rows), lines = new Float64Array(X.length * h), out = new Float64Array(X.length * Y.length);
    for (let y = 0; y < h; y++) X.forEach(([from, list], x) => { let sum = 0; for (let k = 0; k < list.length; k++) sum += list[k] * data[y * w + from + k]; lines[y * X.length + x] = sum; });
    Y.forEach(([from, list], y) => list.forEach((part, k) => { for (let x = 0; x < X.length; x++) out[y * X.length + x] += part * lines[(from + k) * X.length + x]; }));
    return out.map(v => within(v, 0, 255));
}

/** Movie.fromPlanes in LossPlanes.lean, for loss.mjs. A JPEG file has the fewest samples with which there is at least one for each value. */
function fromPlanes(photo, name, w, h, more) {
    const known = [], read = less => known[less] ??= planesIn(photo, name, less), enough = (i, less) => { const p = read(0)[i], each = i ? 2 : 1; return w <= each * p.across / (1 << less) && h <= each * p.down / (1 << less); };
    const planes = read(0).map((plane, i) => photo.kind === "webp" ? plane : read([3, 2, 1, 0].find(less => !less || enough(i, less)))[i]), n = w * h, half = (w + 1 >> 1) * (h + 1 >> 1);
    const [y, u, v] = [0, 1, 2].map(i => planes[i] ? smaller(planes[i], w, h, 1) : new Float64Array(n).fill(128)), [blue, red] = [1, 2].map(i => planes[i] ? smaller(planes[i], w, h, 2) : new Float64Array(half).fill(128)), levels = new Float64Array(3 * n), shared = new Float64Array(2 * half);
    for (let i = 0; i < n; i++) { const r = y[i] + 1.402 * (v[i] - 128), b = y[i] + 1.772 * (u[i] - 128); levels.set([r, (y[i] - 0.299 * r - 0.114 * b) / 0.587, b].map(level => level + more), 3 * i); }
    for (let i = 0; i < half; i++) shared.set([blue[i], red[i]], 2 * i);
    return { w, h, levels, shared };
}

/* ---- The result ---- */

/** What the four segments of a file have if its usual steps are at this place: the usual ones, finerSteps, coarserSteps and flatSteps in Lossy.lean */
function segmentsFor(base) {
    const all = [...waveSteps.keys()], finer = all.find(n => 27 * waveSteps[base] <= 32 * waveSteps[n]), coarser = all.findLast(n => 32 * waveSteps[n] <= 37 * waveSteps[base]);
    const filters = [base, finer, coarser, base].map(place => { const level = Math.floor((waveSteps[place] >> 2) * 200 / 256); return level < 2 ? 0 : Math.min(63, level); });
    return { places: [base, finer, coarser, 22], filters };
}

/** The place of the steps in a lossy file, and how many places before it those of means are (RFC 6386, 9.3 to 9.6). If there are segments, they have
 * the steps of segmentsFor(). The last one is for flat squares, and only if the usual steps are coarse for colors. */
function stepsIn(file) {
    const at = file.indexOf("VP8 ") + 18;
    let next = at + 2, value = file.readUInt16BE(at), range = 255, shift = 0;
    const bit = () => {
        const split = 1 + ((range - 1) * 128 >> 8), found = value >= split << 8;
        if (found) { range -= split; value -= split << 8; } else range = split;
        for (; range < 128; range <<= 1) { value <<= 1; if (++shift === 8) { shift = 0; value |= file[next++]; } }
        return Number(found);
    };
    const number = n => { let all = 0; while (n--) all = 2 * all + bit(); return all; };
    const signed = n => bit() ? number(n) * (bit() ? -1 : 1) : 0;
    number(2);
    const segments = bit() ? { map: bit(), data: bit(), absolute: bit(), places: [0, 0, 0, 0].map(() => signed(7)), filters: [0, 0, 0, 0].map(() => signed(6)) } : null;
    const shares = segments && [0, 0, 0].map(() => bit() ? number(8) : 255);
    number(1);
    const filter = number(6);
    number(3);
    if (bit()) { if (bit()) for (let i = 0; i < 8; i++) if (bit()) number(7); }
    number(2);
    const places = [number(7), ...Array.from({ length: 5 }, () => signed(4))], [base, , , , colorMean] = places;
    if (segments) {
        const want = segmentsFor(base), flat = meanSteps[Math.min(117, Math.max(0, base + colorMean))] >= 12, same = (a, b) => a.join() === b.join();
        if (!(segments.map && segments.data && segments.absolute && same(segments.places, want.places) && same(segments.filters, want.filters) && filter === want.filters[0] && (flat || shares[2] === 255)))
            throw new Error(`the segments are ${JSON.stringify({ ...segments, shares })}`);
        divided++;
    }
    return places;
}
/** stepsOf in Lossy.lean, as places */
function wanted(quality, photo) {
    const [top, bottom] = quality < 75 ? [quality, 150] : [quality - 50, 50], place = Array.from({ length: 128 }, (_, n) => n).findLast(n => top * 127 ** 3 <= bottom * (127 - n) ** 3), usual = Math.min(127, place + Math.min(2, Math.max(0, place - 5) >> 2));
    const base = photo ? Math.min(127, usual + Math.min(2, Math.floor(usual / 10))) : usual, finer = photo ? within(base - 3, 8, 15) : 15, second = finer + 1 >> 1;
    return [base, -finer, -second, -second, -finer, 0];
}

/** What a lossy file has, for loss.mjs */
function valuesOf(file, name, w, h) {
    writeFileSync(name, file);
    const data = ffmpeg(["-flags", "bitexact"], name), n = w * h, half = (w + 1 >> 1) * (h + 1 >> 1);
    if (data.length !== n + 2 * half) throw new Error(`FFmpeg gives ${data.length} bytes for the result`);
    return { kind: 1, shared: true, w, h, planes: [[0, n], [n, half], [n + half, half]].map(([at, size], i) => ({ value: fromVideo(data.subarray(at, at + size), !i) })) };
}

/** How much of the limits a result needs, and with which source: 1 is the most that is right. */
async function judged(photo, make, anySteps = false) {
    const { data, width: w, height: h } = await make(photo.file, photo.options), file = Buffer.from(data), names = ["source", "result"].map(name => join(temp, name));
    if (file.includes("VP8L") || !file.includes("VP8 ")) return { exact: true };
    const steps = stepsIn(file).join(), tuned = steps === wanted(photo.options.quality, true).join();
    if (!anySteps && !tuned && (photo.scene !== "strong" && photo.options.colors !== "fine" || steps !== wanted(photo.options.quality, false).join())) throw new Error(`the steps are ${steps}`);
    const result = valuesOf(file, names[1], w, h), tries = [];
    // "fast" promises no limits of its own quality (docs/correctness.md). For photos, it kept those of 70 at the most.
    const quality = photo.options.effort === "fast" ? Math.min(photo.options.quality, 70) : photo.options.quality;
    writeFileSync(names[0], photo.file);
    tries.push(["planes", compare(fromPlanes(photo, names[0], w, h, wrong(quality, photo)), result, quality).need]);
    if (tries[0][1] > 1) {
        const { data: pixels } = await sharp((await make(photo.file, { ...photo.options, format: "png", colors: "auto" })).data).ensureAlpha().raw().toBuffer({ resolveWithObject: true });
        tries.push(["pixels", compare({ w, h, pixels: Float64Array.from(pixels, (v, i) => i % 4 < 3 ? v + wrong(quality, photo) : v) }, result, quality).need]);
    }
    const [source, need] = tries.reduce((a, b) => b[1] < a[1] ? b : a);
    return { need, source, tuned, bytes: file.length };
}

/* ---- All of them ---- */

const end = Date.now() + 1000 * seconds, seen = {}, refused = [];
let made = 0, divided = 0, tuned = 0, usual = 0, exact = 0, most = 0, more = 0, before = 0;
for (let number = first; number < first + (seconds < Infinity ? Infinity : count) && Date.now() < end; number++) {
    const photo = await example(number), key = `${photo.scene} ${photo.options.effort}`, tally = seen[key] ??= { all: 0, refused: 0, old: 0, most: 0 }, found = await judged(photo, convert).catch(error => ({ error: error.message }));
    made++;
    tally.all++;
    if (found.exact) { exact++; continue; }
    if (found.tuned) tuned++; else if (!found.error) usual++;
    const others = [];
    if (found.error || found.need > 1 || process.env.OLD_ALL) for (const make of olds) others.push(await judged(photo, make, true).catch(error => ({ error: error.message })));
    const [last] = others;
    if (last?.need > 1) { before++; tally.old++; }
    if (last && !last.error && !(last.need > 1) && (found.error || found.need > 1)) more++;
    if (!found.error && found.need <= 1) { most = Math.max(most, found.need); tally.most = Math.max(tally.most, found.need); continue; }
    tally.refused++;
    refused.push({ number, need: found.need ?? Infinity, tuned: found.tuned });
    console.log(`${photo.text}: ${found.error ?? `${found.need.toFixed(2)} times the limits (${found.source}, ${found.tuned ? "steps for photos" : "usual steps"})`}${others.length ? `; before: ${others.map(o => o.error ?? (o.exact ? "lossless" : o.need.toFixed(2))).join(", ")}` : ""}`);
}
rmSync(temp, { recursive: true });
console.log(Object.entries(seen).sort().map(([key, { all, refused, old, most }]) => `${key}: ${refused} of ${all}${process.env.OLD_ALL ? ` (before ${old})` : ""}, most ${most.toFixed(2)}`).join("; "));
console.log(`${made} photos from ${first} of seed ${seed}: ${tuned} files with the steps for photos, ${usual} with the usual ones, ${divided} with several kinds, ${exact} lossless. ${refused.length} refused${olds.length ? `, ${more} of them were right before` : ""}${process.env.OLD_ALL ? ` (${before} refused before)` : ""}`);
if (!tuned) throw new Error("No file has the steps for photos");
if (made > 8 && !divided) throw new Error("No file has several kinds of steps");
process.exitCode = refused.length ? 1 : 0;
