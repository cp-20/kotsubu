// Count the passes through each loop while the common module converts files, in the version that compact.sh makes with COUNT=1.
// CBMC proves how many passes one run of a loop can have. This is about all of its runs in a conversion: passes.txt has a bound
// for each loop, linear in file bytes, source and result pixels and the number of frames. That isn't proven,
// but this looks at files of all kinds, and at those that make as much work as possible. Copying 16 bytes counts like a pass.
// Loops that always have the same number of passes don't count, because the compiler unrolls most of them.
// Only loops with LOOP() or COUNTS() behind them can count. unmarked.mjs finds the others, and test/pass-table.test.mjs fails if they have no reason for that.
//
//   node passes.mjs RASTER_MJS [--rounds N] [--seed N] [--files FOLDER] [--write] [KIND...]
//
// FOLDER has files that run.sh and readers/run.sh have made with KEEP=FOLDER. With them, each loop has to run, or be in NEVER. --write
// makes passes.txt again, but keeps the limits that still fit. It should see a few thousand rounds.
import { readFileSync, readdirSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { parseArgs } from "node:util";
import sharp from "sharp";
import { animation, belowAvif, convert as convertFile, repack } from "../../src/engine/core.mjs";
import { choices, chosen, fits } from "../../src/engine/options.mjs";
import { automatic, longAvif } from "../../test/automatic.mjs";
import { countFrames, flat, flatMovie } from "../../test/inputs.mjs";
import { addNoise, run as runCase, source } from "../../test/memory-cases.mjs";
import { boundFor, mostPasses, NEVER, parseTable, readTable, units } from "./pass-table.mjs";
import { chance, gifFile, many, ownChance, pixels, timesOf } from "./readers/sources.mjs";
import { rareFiles } from "./rare.mjs";
import { stretches } from "./stretch.mjs";
import { extraSamples, farCoefficients, fullTable, groupsOfCodes, manyDecisions, randomBlocks, restoredParts, sharedTables, worstFiles } from "./readers/writers/worst.mjs";

/* ---- The bounds ---- */

// All loops together: passes for each byte, each pixel, the start and each further frame. Count pixels in whole
// 16 × 16 squares because even short rows have a start.
// gamma_levels fills the table for up to 2^16 samples once per file, in at most 256 runs.
// A small frame can store only what changed, try two filters and repeat the better one. Each deflate_start clears 81,920 bytes of Tables,
// and set_costs counts 256 literals and 544 entries of Uses per group of eight rows (two groups in a square).
// With effort: "small", there are more tries, and some look for the cheapest way: up to 97,000 passes for a frame of 16 × 16 pixels, which take little time.
const pngFrame = 120000;
// Each GIF frame clears the table of strings and what is in front of its pixels (lzw_begin), and sets all 256 colors in both.
const gifFrame = 2053 + 2 * 256;
// A small frame is also tried without losses, in several ways. Each of them makes tables and codes for more than 1,000 symbols, even for a few
// pixels. All of this together takes up to 23,000 passes.
const webpFrame = 30000;
const reading = {
    jpeg: [500, 50, 1000000], png: [120, 8, 100000], gif: [8, 6, 40000, gifFrame], bmp: [3, 4, 2000], webp: [60, 16, 100000], tiff: [350, 150, 400000], rgba: [0, 8, 2000],
};
// The same for a result. Even for a picture of 20 × 20 pixels, the lossless WebP encoder compares many ways to group its codes. All of them together
// take up to 190,000 passes, which is less than half a millisecond, and the ways with fewer colors about as many again, twice if alpha moves. With effort: "small", frames of PNG files took up to about 110 passes for each pixel.
const writing = { webp: [0, 25, 650000, webpFrame], png: [0, 120, 100000, pngFrame], jpeg: [0, 20, 100000], "baseline-jpeg": [0, 20, 100000], rgba: [0, 3, 1000], avif: [0, 3, 1000], repacked: [0, 3, 100000] };
// With "auto", a picture can become a WebP file, or go to the module for AVIF after all. "simple" can write both a PNG and a JPEG file.
const both = (a, b) => a.slice(0, 3).map((n, i) => n + b[i]);
writing.auto = both(writing.webp, writing.avif);
writing.simple = both(writing.png, writing.jpeg);

// Only JPEG files can be repacked, and they have conversions of their own here.
const formats = Object.keys(writing).filter(to => to !== "repacked");

const whole = side => Math.ceil(side / 16) * 16;
const inSquares = ({ x, y, w, h, gone }) => ({ x: x & ~15, y: y & ~15, w: whole(x + w) - (x & ~15), h: whole(y + h) - (y & ~15), gone });
const linear = ([each, pixel, start, again = 0], n, pixels, frames) => each * n + pixel * pixels + start + again * (frames - 1);

const table = new URL("passes.txt", import.meta.url);

/* ---- Conversions ---- */

// The options that choose between ways through the encoders, and each value of each one alone
const single = Object.entries(choices).flatMap(([name, values]) => values.slice(1).map(value => ({ [name]: value })));
const waysFor = (to, one) => {
    const some = Object.fromEntries(Object.entries(choices).map(([name, values]) => [name, one(values)]));
    return chosen({ ...some, lossless: fits(to, some.lossless) ? some.lossless : "auto" });
};

const { positionals: [file, ...wanted], values: { rounds, seed, files, write } } = parseArgs({
    allowPositionals: true,
    options: { rounds: { type: "string", default: "600" }, seed: { type: "string", default: "1" }, files: { type: "string" }, write: { type: "boolean" } },
});
if (write && (!files || wanted.length)) throw new Error("Use --write with --files and all kinds.");
const inputs = files ? readdirSync(files).sort() : [];
if (files && !inputs.length) throw new Error("No files from the reader tests in " + files);
const { default: create } = await import(pathToFileURL(file));
const wasm = new WebAssembly.Module(readFileSync(file.replace(/mjs$/, "wasm")));
let heap;
const v = await create({
    instantiateWasm(imports, receive) {
        const instance = new WebAssembly.Instance(wasm, imports);
        heap = Object.values(instance.exports).find(x => x instanceof WebAssembly.Memory);
        receive(instance, wasm);
        return instance.exports;
    },
});

// The counts in memory have the file, the function, the line, the kind and the passes.
const LOOP = 0, FEW_BYTES = 2, SIZE = 24;
function names() {
    const memory = new DataView(v.HEAPU8.buffer), text = at => Buffer.from(v.HEAPU8.subarray(at, v.HEAPU8.indexOf(0, at))).toString(), list = [], places = new Map();
    for (let at = v._loop_counts(); at < v._loop_counts_end(); at += SIZE) {
        const [from, where, line, kind] = [0, 4, 8, 12].map(i => memory.getUint32(at + i, true)), file = text(from).replace(/.*\/native\//, "").replace(/^native\//, "").replace(/^vp8\/\.\.\//, "");
        if (kind > FEW_BYTES) throw new Error(`Unknown loop counter kind ${kind} in ${file} at line ${line}`);
        // An SVG file pays for its work, see svg/work.h.
        if (kind === FEW_BYTES || file.startsWith("svg/")) continue;
        const group = `${file} ${text(where)}${kind === LOOP ? "" : " copy"}`;
        list.push({ at, group, line });
        places.set(group, (places.get(group) ?? new Set()).add(line));
    }
    return list.map(({ at, group, line }) => {
        const lines = [...places.get(group)].sort((a, b) => a - b);
        return { at, name: lines.length > 1 ? `${group} ${lines.indexOf(line) + 1}` : group };
    });
}
const loops = names(), compiled = new Set(loops.map(loop => loop.name));

// The passes of each loop since the last call
function counted() {
    const memory = new DataView(v.HEAPU8.buffer), found = new Map();
    for (const { at, name } of loops) {
        const passes = Number(memory.getBigUint64(at + 16, true));
        if (passes) found.set(name, (found.get(name) ?? 0) + passes);
        memory.setBigUint64(at + 16, 0n, true);
    }
    return found;
}

// How many frames the last source has. The result has fewer if nothing changes in some, but all of them have to be read.
let drawn = 0;
function look(file) {
    try {
        drawn = timesOf(Buffer.from(file.buffer, file.byteOffset, file.byteLength)).length;
    }
    catch {
        drawn = 0;
    }
}
const convert = (v, file, ...rest) => (look(file), convertFile(v, file, ...rest)), run = (v, kind, file, ...rest) => (look(file), runCase(v, kind, file, ...rest));

// Where the last result is. JavaScript doesn't tell how large a refused picture is, but C does if it knew that before.
let last = 0;
for (const name of ["_proxy_convert", "_proxy_repack"]) {
    const call = v[name];
    v[name] = (...values) => last = call(...values);
}
function sizesOf(result) {
    if (!result.status || !last) return result;
    const [width, height, originalWidth, originalHeight, frames] = v.HEAPU32.subarray(last / 4 + 1, last / 4 + 6);
    return { width, height, originalWidth, originalHeight, frames };
}

const shares = new Map(), runs = new Map(), bounds = write ? new Map() : readTable(readFileSync(table, "utf8"), compiled, NEVER);
let wrong = 0, conversions = 0;
const complain = text => {
    wrong++;
    console.error(text);
};
function compareAll(found, from, to, [n, before, after, frames]) {
    const passes = found.values().reduce((sum, passes) => sum + passes, 0), bound = linear(reading[from], n, before, frames) + linear(writing[to], 0, after, frames);
    return { passes, bound, share: passes / bound };
}
function compare(about, from, to, found, sizes) {
    const all = compareAll(found, from, to, sizes);
    if (all.share > 1) complain(`${about}: ${all.passes} passes, but the bound is ${all.bound}.`);
    for (const [loop, passes] of found) {
        if (!runs.has(loop)) runs.set(loop, []);
        // All of them together would need gigabytes.
        if (write) {
            runs.get(loop).push([passes, ...sizes]);
            continue;
        }
        const bound = bounds.get(loop), most = bound ? mostPasses(bound, sizes) : 0;
        if (passes > most) complain(`${about}: ${passes} passes of ${loop}, but the bound is ${most}.`);
    }
}

// What the last conversion did
let counts;
// `parts` are the frames of an animation with small changes. It counts like it does for the limits, and otherwise every frame counts as
// a whole.
function count(name, from, to, n, refused, work, parts) {
    counted();
    last = drawn = 0;
    const r = work(), found = counted(), { originalWidth: w = 0, originalHeight: h = 0, width = 0, height = 0, frames: known } = sizesOf(r), frames = known > 1 ? Math.max(known, drawn) : 1;
    const [before, after] = parts ? countFrames(whole(w), whole(h), whole(width), whole(height), parts.map(inSquares)) : [whole(w) * whole(h) * frames, whole(width) * whole(height) * frames];
    const share = compareAll(found, from, to, [n, before, after, frames]).share;
    const about = `${name}, ${from} to ${to}: ${n} bytes, ${w} × ${h} × ${frames} pixels and ${width} × ${height}${parts ? `, which count as ${before} and ${after}` : ""}`;
    conversions++;
    if (refused !== undefined && !!r.status !== refused) complain(`${about}: status ${r.status ?? 0}`);
    counts = { found, sizes: [n, before, after, frames], failed: !!r.status };
    compare(about, from, to, found, counts.sizes);
    for (const kind of [`read ${from}`, `write ${to}`]) if (share > (shares.get(kind)?.share ?? 0)) shares.set(kind, { share, name });
    return r;
}

const { some, one } = chance(+seed), wants = name => !wanted.length || wanted.some(some => name.includes(some));
const formatOf = data => ({ 0x89: "png", 0xff: "jpeg", 0x47: "gif", 0x42: "bmp", 0x52: "webp" })[data[0]] ?? "tiff";

// Repeat the encodings that use less memory on a second attempt. Leave 8 MiB
// free so place_output has to halve its first request of 12 MiB for a movie.
if (wants("less memory")) {
    const reserve = v._malloc(v.HEAPU8.length - v._heap_end() - (8 << 20));
    if (!reserve) throw new Error("Could not reserve the memory for this test.");
    heap.grow = () => { throw new RangeError("Memory limit"); };
    try {
        for (const [kind, from, format, quality] of [
            ["pixels", "rgba", "jpeg", 90], ["jpeg", "jpeg", "webp", 75], ["pixelMovie", "rgba", "webp", 100], ["pixelMovie", "rgba", "webp", 80],
        ]) {
            const file = source(kind, 32, 24);
            count(kind + " with less memory", from, format, from === "rgba" ? 0 : file.length, false,
                () => run(v, kind, file, 32, 24, { format, quality, careful: true }));
        }
        // Without the last picture, all bytes at the edges of a change have to be the same.
        const frames = [{ x: 0, y: 0, w: 32, h: 24 }, { x: 8, y: 8, w: 16, h: 8, other: 1 }];
        for (const [from, make] of Object.entries(flatMovie)) {
            const file = make(32, 24, frames);
            count("a small change with less memory", from, "webp", file.length, false, () => convert(v, file, from, { width: 0, height: 0, format: "webp", quality: 80, careful: true }), frames);
        }
    } finally {
        delete heap.grow;
        v._free(reserve);
    }
}

for (const [name, [make, code = "read", options = { width: 16 }]] of Object.entries(worstFiles())) {
    if (!wants(name)) continue;
    const data = await make(), from = formatOf(data);
    count(name, from, "png", data.length, code !== "read", () => convert(v, data, from, { width: 0, height: 0, format: "png", quality: 90, ...options }));
}

// Only writing
const random = chance(+seed), pictures = {
    noise: (w, h) => random.noise(4 * w * h), "opaque noise": (w, h) => random.noise(4 * w * h).map((x, i) => i % 4 === 3 ? 255 : x),
    "two colors": (w, h) => Buffer.concat(many(w * h, () => Buffer.alloc(4, random.some(2) ? 255 : 0))), "random kinds": (w, h) => pixels(random, w, h),
};
for (const [name, make] of Object.entries(pictures)) for (const [w, h] of [[512, 512], [8192, 1], [1, 8192], [3, 3]]) for (const to of formats) for (const quality of [60, 90, 100])
    if (wants("only " + name)) {
        const data = make(w, h);
        count(`only ${name}, ${w} × ${h}, quality ${quality}`, "rgba", to, 0, false, () => convert(v, data, "rgba", { width: 0, height: 0, format: to, quality }, { width: w, height: h }));
        if (["webp", "png"].includes(to)) for (const values of single) if (fits(to, values.lossless)) count(`only ${name}, ${w} × ${h}, quality ${quality}, ${JSON.stringify(values)}`, "rgba", to, 0, false,
            () => convert(v, data, "rgba", { width: 0, height: 0, format: to, quality, ways: chosen(values) }, { width: w, height: h }));
    }

// Short patterns, where the same four pixels come at several distances, in pictures that are small enough for the search of the cheapest
// way. Each digit is a color. There are others at the beginning: some so that no pixels are packed, or too many for a palette.
if (wants("patterns")) for (const others of [20, 300]) for (const [digits, w, h] of [["01012101112101", 400, 400], ["01230123120", 400, 400], ["10110111110131131", 14, 7796], ["110343111003122313511151", 45, 272]]) {
    const data = Buffer.alloc(4 * w * h);
    for (let i = 0; i < w * h; i++) data.writeUInt32LE((0xff000000 | Math.imul(1 + (i < others ? 100 + i : +digits[i % digits.length]), 0x9e3779b1) >>> 8) >>> 0, 4 * i);
    count(`patterns, ${digits}, ${w} × ${h}, ${others} other colors`, "rgba", "webp", 0, false, () => convert(v, data, "rgba", { width: 0, height: 0, format: "webp", quality: 100 }, { width: w, height: h }));
}

// Very thin pictures. The resizer keeps rows of them for a long time, and moves these more often than in others.
if (wants("thin")) for (const [w, h] of [[1, 8192], [3, 7329]]) for (const height of [12, 48, 160, 420, 700]) for (const kind of ["noise", "opaque noise"]) {
    const data = pictures[kind](w, h);
    count(`thin ${kind}, ${w} × ${h}, height ${height}`, "rgba", "rgba", 0, false, () => convert(v, data, "rgba", { width: 0, height, format: "rgba", quality: 90 }, { width: w, height: h }));
}

// A movie whose last frame is damaged. Until then, there is as much work as for all others.
if (wants("a damaged end")) for (const [w, h, frames] of [[2053, 3, 2], [3, 2053, 6]]) for (const format of ["png", "webp"]) for (const quality of [80, 100]) {
    const data = Buffer.from(flat.animated(w, h, frames));
    data.fill(255, data.lastIndexOf("VP8L") + 13);
    count(`a damaged end, ${w} × ${h}`, "webp", format, data.length, true, () => convert(v, data, "webp", { width: 0, height: 0, format, quality }));
}

const stretched = new Set();
for await (const { name, from, to, options, make, sizes: [small, large, most] } of stretches(v)) {
    if (!wants(`stretched: ${name}`)) continue;
    const two = [];
    let known = from;
    for (const size of [small, large]) {
        const { data, raw, parts, kind, w, h, width = 0, height = 0 } = await make(size), values = { width, height, ...height && { place: [32768, 32768] }, format: to, ...options };
        known ??= formatOf(data);
        count(`stretched: ${name}, ${size}`, known, to, raw ? 0 : data.length, to === "repacked" ? undefined : false,
            () => to === "repacked" ? repack(v, data, chosen({ effort: "small" })) : kind ? run(v, kind, data, w, h, values) : convert(v, data, known, values, raw), parts);
        for (const loop of counts.found.keys()) stretched.add(loop);
        two.push(counts);
    }
    // Some loops have less to do for the second size. Then the largest one counts with at least as much.
    const far = (a, b) => Math.max(b, a + (b - a) * (most - small) / (large - small)), [a, b] = two;
    if (a.failed || b.failed || large === most) continue;
    compare(`stretched: ${name}, ${known} to ${to} ${options.quality ?? ""}, from ${small} and ${large} to ${most}`, known, to,
        new Map([...b.found].map(([loop, passes]) => [loop, Math.round(far(a.found.get(loop) ?? 0, passes))])), b.sizes.map((size, i) => far(a.sizes[i], size)));
}

const [stills, movies] = await addNoise(() => v, []), kinds = [...stills, ...movies].filter(kind => kind !== "pixels" && kind !== "pixelMovie" && wants(kind)), cases = [];
// Each frame needs a new row and column, and colors with half the resolution need two pixels.
const least = { growing: [15, 6], tiffOld: [2, 2], tiffOldTile: [2, 2] };
for (let i = 0; i < rounds && kinds.length; i++) {
    const kind = kinds[i % kinds.length], moving = movies.includes(kind), [leastW, leastH] = least[kind] ?? [1, 1];
    // Sides of all magnitudes
    let w, h;
    do [w, h] = [0, 0].map(() => 1 + some(2 ** (1 + some(13))));
    while (w * h > (moving ? 1 << 18 : 1 << 20) || w * h < 16 || w < leastW || h < leastH);
    cases.push([kind, w, h, { format: one(moving ? ["webp", "png"] : formats), quality: one([60, 90, 100]), width: some(3) && 1 + some(w), height: some(3) ? 0 : 1 + some(h) }]);
}
// Two of three have some options.
const own = chance(+seed + 1);
cases.forEach(([, , , options], i) => { if (i % 3) options.ways = waysFor(options.format, own.one); });
await addNoise(() => v, cases);
for (const [kind, w, h, options] of cases) {
    const data = source(kind, w, h);
    count(`${kind}, ${w} × ${h}, ${JSON.stringify(options)}`, formatOf(data), options.format, data.length, false, () => run(v, kind, data, w, h, options));
    // A part of it
    const part = { ...options, width: 1 + own.some(w), height: 1 + own.some(h), place: [own.some(65537), own.some(65537)] };
    count(`${kind}, ${w} × ${h}, ${JSON.stringify(part)}`, formatOf(data), options.format, data.length, false, () => run(v, kind, data, w, h, part));
}

// Requests with "auto", as the API hands them on
const theirs = chance(+seed + 2), asks = [];
for (let i = 0; i < rounds && kinds.length; i++) asks.push([kinds[theirs.some(kinds.length)], 1 + theirs.some(2 ** (3 + theirs.some(8))), 1 + theirs.some(2 ** (3 + theirs.some(8)))]);
const possible = asks.filter(([kind, w, h]) => w * h <= (movies.includes(kind) ? 1 << 16 : 1 << 20) && w * h >= 16 && w >= (least[kind]?.[0] ?? 1) && h >= (least[kind]?.[1] ?? 1));
await addNoise(() => v, possible);
for (const [kind, w, h] of possible) {
    const data = source(kind, w, h), { asked, still, moving } = automatic(theirs), p = movies.includes(kind) ? moving : still, from = formatOf(data);
    // The module for AVIF would have to be there. JPEG files can't move.
    const moves = movies.includes(kind);
    if (moves && p.format === "avif") continue;
    const options = { ...p, width: theirs.some(3) && 1 + theirs.some(w), height: 0 }, about = `automatic ${kind}, ${w} × ${h}, width ${options.width}, ${JSON.stringify(asked)}`;
    const r = count(about, from, p.format, data.length, moves && p.format === "jpeg", () => run(v, kind, data, w, h, options)), avif = longAvif(theirs, options, r);
    if (avif) count(`${about}, after an AVIF file with ${avif} bytes`, "rgba", "webp", 0, false, () => belowAvif(v, r, options, avif));
}

// Many pairs of rows, even in a small GIF. Try frames that stay the
// same and frames where every color sample changes.
if (wants("large GIF planes")) {
    const w = 16, h = 2048;
    const fills = [[9, 99, 200], [201, 93, 12]].map(rgb => Buffer.alloc(4 * w * h, Buffer.from([...rgb, 255])));
    const frames = many(160, i => ({ w, h, x: 0, y: 0, pixels: fills[i % 2], delay: 1, unit: 10, gone: 0 }));
    for (const data of [flat.movie(1024, 1024, 6), flat.movie(15, 2015, 160), gifFile({ w, h, frames, shared: true, plays: 1 })])
        count("large GIF planes", "gif", "webp", data.length, false, () => convert(v, data, "gif", { width: 0, height: 0, format: "webp", quality: 80 }));
}

// Small changes of a large picture. The work has to stay small, too, wherever they are.
for (const [from, make] of Object.entries(flatMovie)) if (wants("small changes")) {
    const w = 1024, h = 1024, all = { x: 0, y: 0, w, h }, places = {
        pixels: i => ({ x: 2 * (i * 37 % 512), y: 2 * (i * 53 % 512), w: 1, h: 1 }), columns: i => ({ x: 2 * (i * 37 % 512), y: 0, w: 1, h }), rows: i => ({ x: 0, y: 2 * (i * 53 % 512), w, h: 1 }),
        corners: i => ({ x: i % 2 * 1022, y: i % 2 * 1022, w: 2, h: 2, gone: 1 }),
        "a pixel that goes away, after changes above and below it": i => i % 3 ? { x: 500, y: i % 3 * 1000 - 1000, w: 1, h: 1 } : { x: 500, y: 500, w: 1, h: 1, gone: 2 },
    };
    for (const [name, place] of Object.entries(places)) for (const width of [0, 512, 300]) for (const [format, quality] of [["webp", 80], ["webp", 100], ["png", 100]]) {
        const frames = [all];
        // As many as there may be, in a part of the cases
        const times = width === 512 && quality === 80 ? 8 : 1;
        for (let i = 1; frames.length < 2000; i++) {
            // Every other frame changes the same places back.
            frames.push({ ...place(i >> 1), other: i % 2 });
            const [before, after] = countFrames(w, h, width || w, width || h, frames);
            if (before <= 2 ** 26 * times && after <= 2 ** 24 * times) continue;
            frames.pop();
            break;
        }
        const data = make(w, h, frames);
        count(`small changes: ${name}, width ${width}, quality ${quality}`, from, format, data.length, false, () => convert(v, data, from, { width, height: 0, format, quality }), frames);
    }
}

// JPEG files that are large enough to read their data in several parts at once
for (const size of kinds.length ? [1, 2, 3, 4, 6, 8] : []) for (const quality of [30, 80, 98]) for (const [chromaSubsampling, progressive] of [["4:4:4", false], ["4:2:0", false], ["4:2:0", true]]) {
    const [w, h] = [600 + some(100), 520 + some(100)];
    const data = await sharp(pixels(random, w, h), { raw: { width: w, height: h, channels: 4 } }).removeAlpha().toColorspace(size === 3 ? "b-w" : "srgb").jpeg({ quality, chromaSubsampling, progressive, optimizeCoding: false }).toBuffer();
    count(`large JPEG, ${w} × ${h}, quality ${quality}, ${chromaSubsampling}`, "jpeg", "webp", data.length, false, () => convert(v, data, "jpeg", { width: Math.ceil(w / size), height: 0, format: "webp", quality: 60 }));
}

// At quality 100, blocks of black and white noise have more large coefficients
// than fit in a lane's slot. Keep the other blocks plain so the scan is short
// enough for the decoder to use lanes in the first place.
if (wants("many large coefficients")) {
    const width = 512, height = 512, data = chance(1).noise(width * height).map((x, i) => i % 64 < 8 ? (x & 1) * 255 : 128);
    const jpeg = await sharp(data, { raw: { width, height, channels: 1 } }).toColorspace("b-w").jpeg({ quality: 100, optimizeCoding: false }).toBuffer();
    count("many large coefficients", "jpeg", "rgba", jpeg.length, false, () => convert(v, jpeg, "jpeg", { width: 0, height: 0, format: "rgba", quality: 90 }));
}

// Smooth pictures, which lossy formats are for, with parts that change, and with a few levels of alpha
const smooth = (w, h, step, alpha) => Buffer.from(many(4 * w * h, i => {
    const at = i >> 2, x = at % w, y = Math.floor(at / w), near = x < 20 + step * 7 && y < 20, far = x > w - 24 && y > h - 20 - step * 5;
    if (i % 4 === 3) return alpha && x & 32 && y & 32 ? Math.floor(((x >> 1) + y) % alpha * 255 / (alpha - 1 || 1)) : 255;
    return 128 + 90 * Math.sin((x * (i % 4 + 1) + y * 2 + (near || far ? step * 23 : 0)) / 37) + at * 7919 % 5;
}));
const still = { width: 0, height: 0, format: "webp", quality: 60 };
for (const [w, h] of kinds.length ? [[96, 80], [320, 256], [515, 131]] : []) for (const alpha of [0, 1, 2, 4, 16, 100]) {
    const steps = many(4, step => smooth(w, h, step, alpha)), raw = { raw: { width: w, height: h, channels: 4 } }, size = `${w} × ${h}, alpha ${alpha}`;
    for (const [from, data] of [["webp", await sharp(steps[0], raw).webp({ quality: 50, alphaQuality: 100 }).toBuffer()], ["png", await sharp(steps[0], raw).png().toBuffer()]])
        for (const width of [0, w >> 1]) for (const format of ["webp", "png", "jpeg"]) count(`smooth, ${size}, width ${width}`, from, format, data.length, false, () => convert(v, data, from, { ...still, width, format }));
    const frames = [0, 1, 2, 1, 3, 0, 1], all = sharp(Buffer.concat(frames.map(i => steps[i])), { raw: { width: w, height: frames.length * h, channels: 4, pageHeight: h } });
    for (const [from, data] of [["gif", await all.gif().toBuffer()], ["webp", await all.webp({ quality: 50 }).toBuffer()], ["webp", await all.webp({ lossless: true }).toBuffer()]])
        for (const width of [0, w >> 1]) for (const quality of [60, 100]) count(`smooth movie, ${size}, width ${width}, quality ${quality}`, from, "webp", data.length, false, () => convert(v, data, from, { ...still, width, quality }));
}

// A slope of alpha, whose steps repeat only after some pixels. The colors have noise, because the file has losses only with them.
for (const [w, h, dx, dy, step] of kinds.length ? [[256, 256, 1, 1, 2], [640, 480, 2, 6, 21], [321, 193, 11, 20, 32]] : []) {
    const slope = Buffer.from(chance(1).noise(4 * w * h).map((x, i) => i % 4 < 3 ? 96 + x % 64 : (((i >> 2) % w) * dx + Math.floor((i >> 2) / w) * dy) / step));
    const data = await sharp(slope, { raw: { width: w, height: h, channels: 4 } }).png().toBuffer();
    count(`a slope of alpha, ${w} × ${h}`, "png", "webp", data.length, false, () => convert(v, data, "png", still));
}

// Alpha as the sum of a value for the column and one for the row, but `rare` pixels aren't. The encoder tries a second way for it. In the
// second and the third picture, that takes more tokens than there are pixels in a group, and more than there is room for.
for (const [w, h, rare] of kinds.length ? [[320, 200, 50], [1024, 1024, 12], [1400, 1000, 3]] : []) {
    const { some, noise } = chance(3), sums = many(w + h, () => 100 * some(2));
    const pixels = Buffer.from(noise(4 * w * h).map((x, i) => i % 4 < 3 ? 96 + x % 16 : 1 + sums[(i >> 2) % w] + sums[w + Math.floor((i >> 2) / w)] + (x % rare ? 0 : 50)));
    const data = await sharp(pixels, { raw: { width: w, height: h, channels: 4 } }).png({ compressionLevel: 1 }).toBuffer();
    count(`sums as alpha, ${w} × ${h}`, "png", "webp", data.length, false, () => convert(v, data, "png", still));
    if (counts.found.has("vp8l.c vp8l_alpha_again copy") !== rare > 3) complain(`sums as alpha, ${w} × ${h}: the second way is${rare > 3 ? "n't" : ""} shorter`);
}

// The first frame has so many symbols that most of its rows are coded before the second one is there. That one is small, and
// little is left of the first one, because the encoder doesn't collect more frames otherwise.
if (kinds.length) {
    const [w, h] = [1024, 512], first = chance(+seed).noise(4 * w * h).map((x, i) => i % 4 === 3 ? 255 : i < 4 * w * 384 ? x : 128);
    const second = first.map((x, i) => i % 4 < 3 && i < 4 * w * 32 && (i >> 2) % w < 32 ? 255 - x : x), raw = { raw: { width: w, height: 2 * h, channels: 4, pageHeight: h } };
    const data = await sharp(Buffer.concat([first, second]), raw).webp({ lossless: true, effort: 0 }).toBuffer();
    count("a frame with noise before a small one", "webp", "webp", data.length, false, () => convert(v, data, "webp", { ...still, quality: 97 }));
}

// Noise needs far fewer bytes with losses. The writer knows this before it stores a frame without them, however many frames there are.
if (wants("a noisy movie")) {
    const [w, h] = [64, 64], tried = async n => {
        const pixels = chance(+seed).noise(4 * w * h * n).map((x, i) => i % 4 === 3 ? 255 : 96 + x % 64);
        const data = await sharp(pixels, { raw: { width: w, height: h * n, channels: 4, pageHeight: h } }).webp({ lossless: true, effort: 0 }).toBuffer();
        counted();
        convert(v, data, "webp", { ...still, quality: 80 });
        return [...counted()].reduce((sum, [loop, passes]) => loop.startsWith("vp8l-any.c") ? sum + passes : sum, 0);
    };
    const [few, all] = [await tried(20), await tried(100)];
    if (all > few) complain(`a noisy movie: ${few} passes for 20 frames without losses, but ${all} for 100`);
}

// Kinds of data that only large files have, and some files with damage
if (kinds.length) {
    const large = [], raw = { raw: { width: 1500, height: 1500, channels: 4 } }, picture = sharp(smooth(1500, 1500, 0, 0), raw).removeAlpha();
    large.push(["in many bands", "jpeg", await picture.clone().jpeg({ progressive: true, chromaSubsampling: "4:4:4" }).toBuffer()], ["with more than a lap", "webp", await picture.clone().webp({ lossless: true, effort: 0 }).toBuffer()]);
    for (const every of [70, 200, 1000, 65535]) large.push([`with restarts after ${every} blocks`, "jpeg", randomBlocks(1024, every, every % 3)]);
    large.push(["with coefficients behind many zeros", "jpeg", farCoefficients(1024)]);
    const groups = groupsOfCodes(1024, 64, (x, y) => x % 2 ? x : 256 + (128 * y + x / 2) % 400);
    large.push(["with parts that come back", "gif", restoredParts(256)], ["with a full table", "tiff", fullTable(1000, 400)], ["with samples that nobody knows", "tiff", extraSamples(100, 50)], ["with groups that stay in each line", "webp", groups]);
    for (const [name, from, data] of large) for (const width of [0, 1, 2, 4].map(part => part && Math.ceil((from === "webp" ? 1500 : 1024) / part / 2))) count(name, from, "webp", data.length, false, () => convert(v, data, from, { ...still, width }));
    const short = sharedTables(8, 0, 8);
    count("tiles with less rows", "tiff", "png", short.length, undefined, () => convert(v, short, "tiff", { ...still, format: "png" }));
    // The last bytes are missing, and there are more of 255 in front of the marker.
    const cut = Buffer.concat([manyDecisions(64).subarray(0, -200), Buffer.of(255, 255, 255, 0xd9)]);
    count("arithmetic coding, cut", "jpeg", "png", cut.length, undefined, () => convert(v, cut, "jpeg", { ...still, format: "png" }));
    for (const [name, from, data] of large) if (from === "jpeg") for (const width of [0, 512, 256, 128]) {
        const convertIt = data => () => convert(v, data, from, { ...still, format: "png", width });
        count(name, from, "png", data.length, false, convertIt(data));
        for (let i = 0; i < 3; i++) {
            const damaged = Buffer.from(data);
            for (let n = 1 + some(20); n; n--) damaged[1000 % data.length + some(Math.max(1, data.length - 1000))] ^= 1 << some(8);
            count(`${name}, damaged`, from, "png", data.length, undefined, convertIt(damaged));
        }
    }
}

// Interlaced rows come one by one, also if two of them become one.
for (const h of kinds.length ? [2, 1034] : []) {
    const options = { ...still, format: "png", width: 2 }, data = source("deepInterlaced", 4, h);
    count(`deepInterlaced, 4 × ${h}, half`, "png", "png", data.length, false, () => run(v, "deepInterlaced", data, 4, h, options));
}

// Files of the tests for readers. They may be refused. Some results have exactly half of the size.
for (const name of inputs) {
    // Adding a file to a shard must not change the sizes and formats tried on the other files.
    const { some, one } = ownChance(seed, name);
    const data = readFileSync(join(files, name)), from = formatOf(data), to = one(["png", "webp", "jpeg"]), options = { width: some(3) ? 0 : 1 + some(40), height: 0, format: to, quality: one([60, 90, 100]) };
    let w;
    count(name, from, to, data.length, undefined, () => {
        const r = convert(v, data, from, options);
        w = r.originalWidth;
        return r;
    });
    if (w && w % 2 === 0) count(`${name}, half`, from, to, data.length, undefined, () => convert(v, data, from, { ...options, width: w / 2 }));
    if (from === "jpeg") for (const effort of ["balanced", "small"]) count(`${name}, effort ${effort}`, from, "repacked", data.length, undefined, () => repack(v, data, chosen({ effort })));
    const ways = waysFor(to, ownChance(seed, name + " options").one);
    if (ways) count(`${name}, options ${ways}`, from, to, data.length, undefined, () => convert(v, data, from, { ...options, ways }));
}

// Files for loops that nothing else here reaches
for (const [name, { data, frames, to, options = {}, w = 0, h = 0 }] of Object.entries(await rareFiles(+seed))) {
    if (!wants("rare " + name)) continue;
    const { quality = 90, width = 0, height = 0 } = options, values = { format: to, quality, width, height, careful: false, ways: chosen(options) };
    if (to === "avif") {
        // Another module gets the pixels.
        const { originalWidth, originalHeight } = convert(v, data, "", { ...values, format: "png" });
        count(`rare ${name}`, formatOf(data), "rgba", data.length, undefined, () => ({ ...run(v, "other", data, 0, 0, { format: to }), originalWidth, originalHeight, width: originalWidth, height: originalHeight, frames: 6 }));
    } else if (to === "repacked") count(`rare ${name}`, "jpeg", to, data.length, false, () => repack(v, data, chosen({ effort: options.effort })));
    else if (frames) {
        let i = 0;
        count(`rare ${name}`, "rgba", to, 0, false, () => animation(v, { width: w, height: h, frames: frames.length, loops: 0, orientation: 6, next: () => ({ data: frames[i++], ms: 50 }) }, values));
    } else count(`rare ${name}`, w ? "rgba" : formatOf(data), to, w ? 0 : data.length, false, () => w ? convert(v, data, "rgba", values, { width: w, height: h }) : convert(v, data, "", values));
}

// Pictures and films of the random tests, but not the largest ones. They have kinds that nothing above makes. Whether the results are right is up to those tests.
const { properties } = await import("../../test/properties/properties.mjs"), { withWays } = await import("../../test/properties/run.mjs");
for (const [name, { make, holds }] of Object.entries(properties)) for (let i = 0; i < Math.ceil(+rounds / 10) && wants("property " + name) && !["large", "recorded", "drawn"].includes(name); i++) {
    const engine = {
        convert(file, options = {}) {
            const { format = "webp", quality = 90, width = 0, height = 0, careful = 0 } = options, values = { format, quality, width, height, careful, ways: chosen(options) };
            const r = count(`property ${name}, example ${i}`, formatOf(file), format, file.length, undefined, () => convert(v, file, "", values));
            if (r.status) throw new Error("status " + r.status);
            return r;
        },
        async optimize(file, options) { return this.convert(file, options).data; },
    };
    engine.first = engine.convert;
    const random = ownChance(seed, i);
    try { await holds(withWays(name, make(random), random), engine); } catch {}
}

if (!conversions) complain("No conversions.");
// A constant bound is only a guess if nobody knows whether the loop grows. The table has to say so.
const constant = bound => !bound.slice(0, -1).some(Boolean);
if (!wanted.length && !write) for (const [name, bound] of bounds) {
    if (constant(bound) && !bound.open && !stretched.has(name)) complain(`Nothing says whether ${name} grows, but its bound is constant.`);
    if (bound.open && stretched.has(name)) complain(`${name} has an open bound, but now there are inputs that show whether it grows.`);
}
if (files && !wanted.length) {
    for (const name of compiled) if (!runs.has(name) && !NEVER.has(name)) complain(`${name} never runs.`);
    for (const name of NEVER.keys()) if (runs.has(name)) complain(`${name} runs, but it is in NEVER.`);
}
if (write && !wrong) {
    const lines = new Map(), old = parseTable(readFileSync(table, "utf8"));
    for (const [loop, list] of [...runs].sort(([a], [b]) => a < b ? -1 : 1)) {
        const [file, ...name] = loop.split(" "), bound = boundFor(loop, list, old.get(loop)), terms = bound.flatMap((n, i) => n ? [`${n} ${units[i]}`.trim()] : []);
        lines.set(file, [...lines.get(file) ?? [], `    ${name.join(" ")}: ${terms.join(" + ")}${constant(bound) && !stretched.has(loop) ? " ?" : ""}`]);
    }
    const text = [...lines].flatMap(([file, list]) => [file, ...list]).join("\n") + "\n";
    readTable(text, compiled, NEVER);
    writeFileSync(table, text);
}
const open = bounds.values().filter(bound => bound.open).toArray().length;
if (open) console.log(`${open} loops have a constant bound, but no input shows whether they grow.`);
console.log(`passes: ${runs.size} loops in ${conversions} conversions, ${wrong} faults. The largest shares of the bounds for all of them:`);
for (const [kind, { share, name }] of [...shares].sort()) console.log(`  ${kind}: ${(100 * share).toFixed(0)} %, ${name}`);
process.exitCode = wrong ? 1 : 0;
