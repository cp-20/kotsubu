// What does a conversion give if a single request for memory fails? Many blocks are optional: without them, a file gets larger, or the
// work takes longer. So a conversion can go on after a failure, in a way that no other test takes. Here, each request of each conversion
// fails once, and all others succeed: node refusals.mjs [KIND...]
//
//   - In the first attempt, there has to be a result, from this attempt or from the careful one.
//   - If there is no memory at all in the first attempt, and one request fails in the careful one, there is a result or LIMIT_EXCEEDED. It
//     has to be a result if the block was optional, see careful.h.
//   - Each result keeps all rules of its format (`show --strict`), and shows the same as the one without a failure: exactly in formats without
//     losses, and otherwise about as close to the source.
//
// New blocks are also full of a certain byte, so a result can't be right only because of what was there before.
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import sharp from "sharp";
import { createAPI } from "../../../dist/api.mjs";
import { instantiate } from "../../../dist/engine/instance.mjs";
import { convert as convertGiven } from "../../../dist/lite-node.mjs";
import { addNoise, source } from "../../../test/memory-cases.mjs";
import { gifOf } from "../../../test/screens.mjs";
import { chance, gifFile, movie, pngFile } from "./sources.mjs";
import { own, wide } from "../wide.mjs";
const convert = wide(convertGiven);

const build = new URL("../../../build/", import.meta.url).pathname, show = build + "native/lake/bin/show", folder = build + "readers/refusals";
const wasm = new WebAssembly.Module(readFileSync(folder + "/raster.wasm")), wanted = process.argv.slice(2);
rmSync(folder + "/results", { recursive: true, force: true });
mkdirSync(folder + "/results", { recursive: true });

/* ---- Files ---- */

// Files with many empty chunks take long. pixelMovie and pixels aren't files.
const [stills, movies] = await addNoise(() => instantiate(wasm), [["grain", 37, 29], ["lossy", 37, 29], ["lossless", 37, 29], ["fullWebp", 37, 29], ["fullWebpTile", 37, 29], ["storm", 37, 29]]);
const files = [...stills, ...movies].filter(kind => !["chunks", "pixels", "pixelMovie"].includes(kind)).map(kind => [kind, source(kind, 37, 29), movies.includes(kind)]);
const random = chance(5), colors = Array.from({ length: 256 }, (_, i) => [i * 37 & 255, i * 91 & 255, i * 151 & 255]);
for (let i = 0; i < 6; i++) {
    files.push([`gif${i}`, gifFile(movie(random, 3 + i, { side: 40, simple: true, opaque: i % 2 })), true]);
    files.push([`apng${i}`, pngFile(movie(random, 3 + i, { side: 40 })), true]);
}
// The first frame leaves a part of the canvas transparent, and the next one doesn't. The smaller canvas is in reports of a defect.
for (const [w, h, x, y] of [[2, 1, 0, 0], [33, 18, 16, 0], [40, 40, 7, 9]]) {
    const part = { x, y, w: Math.max(1, w >> 1), h: Math.max(1, h >> 1) }, fill = (f, index) => ({ ...f, delay: 10, gone: 1, indices: Array(f.w * f.h).fill(index) });
    files.push([`hole${w}`, gifOf(w, h, colors, [fill(part, 1), fill({ x: 0, y: 0, w, h }, 2), fill(part, 3)]), true]);
}
// A hole in the last frame begins again with pixels, after planes for the others.
files.push(["late", gifOf(20, 17, colors, [1, 2, 3, 4].map(k => ({ x: 0, y: 0, w: 20, h: 17, delay: 10, gone: k === 3 ? 2 : 1, none: k === 4 ? 7 : undefined, indices: Array.from({ length: 340 }, (_, i) => (i + k * (i % 3)) % 9) }))), true]);
// The first frame is smaller with losses, so a reduction at quality 90 goes on with planes behind it. Its frames have to be in the file before that.
// In the second file, a hole in the last frame begins again with pixels.
for (const [name, hole] of [["first", 0], ["firstLate", 1]])
    files.push([name, gifOf(48, 40, colors, [0, 1, 2, 3, 4, 5].map(k => ({ x: 0, y: 0, w: 48, h: 40, delay: 10 + k, gone: hole && k === 4 ? 2 : 1, none: hole && k === 5 ? 7 : undefined, indices: Array.from({ length: 1920 }, (_, i) => hole && k === 5 && i < 9 ? 7 : k && i % 5 ? 9 * k : random.some(250)) }))), true]);
// Only the first and the last pixel change, in a picture with a palette and in one with too many colors. A careful attempt has to
// remember all of the last canvas for a moment to see that.
for (const [name, color] of [["same", () => colors[random.some(200)]], ["sameMany", () => [random.some(256), random.some(256), random.some(256)]]]) {
    const w = 48, h = 48, first = Buffer.from(Array.from({ length: w * h }, () => [...color(), 255]).flat());
    const frames = [0, 1, 2].map(k => { const pixels = Buffer.from(first); for (const at of [0, w * h - 1]) pixels.fill(80 * k, 4 * at, 4 * at + 3); return { x: 0, y: 0, w, h, pixels, delay: 1, unit: 10, gone: 0, blend: 0 }; });
    files.push([name, pngFile({ w, h, frames, plays: 0 }), true]);
}
// A frame with more than 2^19 visible pixels is coded alone, and stored with all of its pixels if there is no memory for that. The second one
// has much more detail, so the encoder needs new memory for it. A part in the middle stays, where some pixels are half transparent, but none next to a change. If they
// were painted twice, they would be less transparent.
{
    const w = 760, h = 760, frames = [0, 1].map(k => {
        const pixels = Buffer.alloc(4 * w * h);
        for (let y = 0, i = 0; y < h; y++) for (let x = 0; x < w; x++, i += 4) {
            const far = Math.max(Math.abs(x - 380), Math.abs(y - 380)), stays = far < 60, inside = far < 40;
            const more = k && !stays ? random.some(80) : 0;
            pixels.set([(x >> 2) + more, (y >> 2) + more, stays ? 90 : 60 + 90 * k + more, inside && x % 4 === 0 && y % 4 === 0 ? 128 : 255], i);
        }
        return { x: 0, y: 0, w, h, pixels, delay: 1, unit: 10, gone: 0, blend: 0 };
    });
    files.push(["alone", pngFile({ w, h, frames, plays: 0 }), true]);
}
// Each alpha value is one for its column and one for its row, so the second way to write it is shorter. The colors have noise, which is for VP8.
{
    const w = 48, h = 48, sums = Array.from({ length: w + h }, () => 100 * random.some(2)), noise = () => random.some(9);
    const pixels = Buffer.from(Array.from({ length: w * h }, (_, i) => { const x = i % w, y = (i - x) / w; return [2 * x + noise(), 2 * y + noise(), x + y + noise(), 20 + sums[x] + sums[w + y]]; }).flat());
    files.push(["sums", pngFile({ w, h, frames: [{ x: 0, y: 0, w, h, pixels, delay: 1, unit: 10, gone: 0, blend: 0 }], plays: 0 }), false]);
}
// A shape with more pixels than fit into one band of rows (MOST_CELLS). Its lines are kept for all bands, and without memory for that, each band follows its outline again.
files.push(["shape", Buffer.from(`<svg xmlns="http://www.w3.org/2000/svg" width="260" height="280"><path fill="#a40" fill-opacity=".7" d="M130 5${Array.from({ length: 1500 }, (_, i) => `L${130 + 125 * Math.sin(i) * (1 - i / 3000)} ${5 + i / 5.6}`).join("")}z"/></svg>`), false]);

/* ---- Conversions ---- */

/** The alpha of a lossy WebP file as it is in its chunk */
function alphaOf(file) {
    for (let at = 12; at < file.length; at += 8 + file.readUInt32LE(at + 4) + (file[at + 4] & 1)) {
        if (file.toString("latin1", at, at + 4) === "ALPH") return file.toString("hex", at + 8, at + 8 + file.readUInt32LE(at + 4));
    }
}

// The result, or the code of an error, and the instances that it took. `refused` has the request that fails in each of them.
async function attempt(input, options, ...refused) {
    const instances = [], { convert } = createAPI({
        core() {
            const v = instantiate(wasm);
            v._refuse_request(refused[instances.length] ?? 0);
            instances.push(v);
            return v;
        },
    });
    return { ...await convert(input, own(options)).catch(error => ({ code: error.code, cause: error.cause })), instances };
}

// All pixels of all screens, with nothing where they are transparent, and the times
async function look(data) {
    const { data: file } = await convert(data, { format: "webp", quality: 100 }), picture = sharp(Buffer.from(file), { animated: true }), { delay, loop, pages } = await picture.metadata();
    const { data: pixels } = await picture.ensureAlpha().raw().toBuffer({ resolveWithObject: true });
    for (let i = 0; i < pixels.length; i += 4) if (!pixels[i + 3]) pixels.fill(0, i, i + 4);
    return { pixels, times: JSON.stringify([delay, loop, pages]) };
}
/** In a still picture with losses, alpha can move a bit, but never from or to 0 and 255. */
const nearAlpha = (before, now) => before > 0 && before < 255 && now > 0 && now < 255 && Math.abs(before - now) <= 8;
function distance(a, b) {
    let sum = 0;
    for (let i = 0; i < a.length; i += 4) for (let k = 0; k < 3; k++) sum += Math.abs(a[i + k] * a[i + 3] - b[i + k] * b[i + 3]) / 255;
    return sum / a.length * 4 / 3;
}

const found = [], results = [], counts = { first: 0, careful: 0, limits: 0, optional: 0 };
for (const [kind, input, moving] of files) {
    if (wanted.length && !wanted.includes(kind)) continue;
    const formats = [["webp", 80], ["webp", 95], ["webp", 100], ["png", 90], ...kind.startsWith("first") ? [["webp", 90]] : [], ...moving ? [] : [["jpeg", 80], ["baseline-jpeg", 95]]];
    if (kind === "shape" || kind === "sums") formats.push(["png", 90, "small"]);
    for (const [format, quality, effort] of formats) for (const width of [undefined, 19]) {
        // This takes long, and the other conversions have nothing that's alone.
        if (kind === "alone" && (quality !== 80 || width)) continue;
        // What matters here is how the shape is drawn.
        if (kind === "shape" && (format !== "png" || !effort || width)) continue;
        const options = { format, quality, ...width && { width }, ...effort && { effort } }, name = `${kind}, ${JSON.stringify(options)}`, seen = new Set();
        const usual = await attempt(input, options), careful = await attempt(input, options, -1);
        if (usual.code || careful.code || careful.instances.length !== 2) { found.push(`${name}: ${usual.code ?? careful.code ?? "one attempt is enough without any memory"}`); continue; }
        if (kind.startsWith("same") && format === "webp" && quality === 100 && careful.data.length > 1.2 * usual.data.length) found.push(`${name}: ${careful.data.length} bytes without any memory in the first attempt, instead of ${usual.data.length}`);
        const lossy = format !== "png" && quality < 100, right = await look(usual.data), exact = lossy && await look((await convert(input, { ...options, format: "webp", quality: 100 })).data);
        // The usual result can be without losses by chance, if that is smaller. Then another one still may have them.
        const most = lossy && 4 + 1.5 * Math.max(distance(exact.pixels, right.pixels), distance(exact.pixels, (await look(careful.data)).pixels));
        async function check(result, about) {
            const key = createHash("sha256").update(result.data).digest("hex");
            if (seen.has(key)) return;
            seen.add(key);
            results.push([`${folder}/results/${results.length}`, `${name}: ${about}`]);
            writeFileSync(results.at(-1)[0], result.data);
            const { pixels, times } = await look(result.data), same = i => pixels[i] === right.pixels[i];
            if (times !== right.times || pixels.length !== right.pixels.length) found.push(`${name}: ${about}: other times or sizes`);
            else if (lossy ? !pixels.every((a, i) => i % 4 !== 3 || same(i) || (!moving && nearAlpha(exact.pixels[i], a))) || distance(exact.pixels, pixels) > most : !pixels.every((_, i) => same(i)))
                found.push(`${name}: ${about}: another picture${lossy ? `, ${distance(exact.pixels, pixels).toFixed(2)} from the source instead of ${most.toFixed(2)}` : ""}`);
        }
        const alphas = new Map();
        await check(usual, "no failure");
        await check(careful, "no memory in the first attempt");
        for (let k = 1; k <= usual.instances[0]._requests(); k++, counts.first++) {
            const result = await attempt(input, options, k), about = `without block ${k} of the first attempt`;
            if (result.code) found.push(`${name}: ${about}: ${result.code} ${result.cause ?? ""}`);
            else await check(result, about);
            if (!result.code && result.instances.length === 1) {
                const alpha = alphaOf(Buffer.from(result.data));
                alphas.set(alpha, [...alphas.get(alpha) ?? [], k]);
            }
        }
        // Without any of the blocks for the second way, the alpha of the first one stays: always the same bytes, without a filter. Other failures
        // can lead to a lossless file, which has none.
        if (kind === "sums" && format === "webp" && quality === 80 && !width) {
            const second = alphaOf(Buffer.from(usual.data)), others = [...alphas].filter(([alpha]) => alpha && alpha !== second), [[first, blocks] = []] = others;
            if (others.length !== 1 || !first?.startsWith("01") || !second?.startsWith("0d") || second.length >= first.length || blocks.length < 2)
                found.push(`${name}: the alpha is ${others.map(([alpha, blocks]) => `${alpha?.slice(0, 20)}… without block ${blocks.join(", ")}`).join(" and ")}, and usually ${second?.slice(0, 20)}…`);
        }
        for (let k = 1; k <= careful.instances[1]._requests(); k++, counts.careful++) {
            const result = await attempt(input, options, -1, k), about = `without block ${k} of the careful attempt`, optional = result.instances[1]._refused_optional();
            counts.optional += optional;
            counts.limits += result.code === "LIMIT_EXCEEDED";
            if (result.code && (result.code !== "LIMIT_EXCEEDED" || optional)) found.push(`${name}: ${about}, which is ${optional ? "optional" : "required"}: ${result.code} ${result.cause ?? ""}`);
            else if (!result.code) await check(result, about);
        }
    }
}
for (let i = 0; i < results.length; i += 100) {
    const some = results.slice(i, i + 100);
    execFileSync(show, ["--strict", ...some.map(([file]) => file)], { encoding: "utf8", maxBuffer: 1 << 26 }).trim().split("\n").forEach((line, k) => {
        if (line !== "{}") found.push(`${some[k][1]}: ${line}`);
    });
}
for (const line of found.slice(0, 60)) console.log(line);
console.log(`${counts.first} failures in the first attempt and ${counts.careful} in the careful one (${counts.optional} of optional blocks, ${counts.limits} with LIMIT_EXCEEDED), ${results.length} different results, ${found.length} mistakes`);
if (!wanted.length && (counts.optional < 100 || counts.limits < 100)) throw new Error("There are too few failures.");
process.exitCode = found.length ? 1 : 0;
