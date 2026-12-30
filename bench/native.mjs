// node bench/native.mjs whole|equal|options|server|memory [--every=N] [--part=I/N] [--side=N] [--before=FOLDER]: Kotsubu next to sharp and FFmpeg
//
// Those two are native programs with AVX and threads, and Kotsubu is WebAssembly in one thread. All of them run on the same machine in turns.
//   whole    From the file to a WebP at quality 80: CPU time, time on the clock, bytes, SSIMULACRA2, and what happens to animations
//   equal    Everybody writes the same small picture at several qualities: the bytes at equal SSIMULACRA2. Uses all CPUs.
//   options  What each option of Kotsubu changes. --before is the folder of another Kotsubu, such as `npm pack kotsubu@0.4.0`.
//   server   Pictures per second on all CPUs, memory, the start of a process, and the size of what is installed. --package is the file of
//            `npm pack` for a version that isn't on npm yet.
//   memory   The largest memory of a new process for each picture
// Each step writes native-STEP-PART.json, and native-join.mjs makes one file of them.
import assert from "node:assert/strict";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, statSync, writeFileSync } from "node:fs";
import { availableParallelism, tmpdir } from "node:os";
import { join, resolve } from "node:path";
import sharp from "sharp";
import { bySharp, densityFor, ffmpeg, ffmpegArguments, kotsubu, quiet, run, timedProcess } from "./others.mjs";
import { present, scope } from "./pictures.mjs";
import { distance, programs, save, still } from "./quality.mjs";
import { median } from "./stats.mjs";
import { decoded, movesOf, reduced } from "./versus.mjs";

const [step] = process.argv.slice(2), { chosen, part, every, root } = scope(), option = name => process.argv.find(a => a.startsWith(`--${name}=`))?.slice(name.length + 3);
const temp = mkdtempSync(join(existsSync("/dev/shm") ? "/dev/shm" : tmpdir(), "native-")), at = name => join(temp, name), rows = {}, started = performance.now();
const { there, absent } = present(chosen), FF = await ffmpeg(), tools = await programs(), one = await kotsubu(), any = { limitInputPixels: false };
sharp.cache(false);
const usual = sharp.concurrency(), alone = work => { sharp.concurrency(1); return work().finally(() => sharp.concurrency(usual)); };

const round = (n, digits = 2) => +n.toFixed(digits), middle = list => list[0].map((_, i) => round(median(list.map(t => t[i])), 3));
const score = async (a, b) => round(Number((await run(join(tools, "ssimulacra2"), [a, b])).stdout));
const rgba = data => sharp(data, any).toColourspace("srgb").ensureAlpha().raw().toBuffer({ resolveWithObject: true });
const opaque = raw => { let sum = 0; for (let i = 3; i < raw.length; i += 4) sum += raw[i]; return sum / (raw.length / 4); };
const levels = async data => { const { channels } = await sharp(data).stats(), [r, g = r, b = r] = channels.map(c => c.mean); return [r, g, b]; };
async function each(list, lanes, work) {
    const queue = [...list]; let done = 0;
    await Promise.all(Array.from({ length: lanes }, async (_, lane) => { for (let p; (p = queue.shift());) {
        await work(p, lane).catch(error => { console.log(p.id, "FAILED", error.message.slice(0, 300)); rows[p.id] = { ...rows[p.id], failed: error.message.slice(0, 200) }; });
        if (++done % 25 === 0 || done === list.length) console.log(`${done} of ${list.length} pictures, ${((performance.now() - started) / 1000).toFixed(0)} s`);
    } }));
}
/** [ms of CPU, ms on the clock] of something in this process, with all threads of libvips and V8 */
async function timed(work) { const c = process.cpuUsage(), t = performance.now(); await work(); const wall = performance.now() - t, u = process.cpuUsage(c); return [(u.user + u.system) / 1e3, wall]; }

/* ---- From file to file ---- */

/** The frames of a file, and how long each stays. sharp doesn't read animated PNG files. */
async function timeline(file) {
    const about = await sharp(file, any).metadata(), png = about.format === "png", frames = movesOf(file, about)[0]; let { delay: delays = [], loop } = about;
    if (png && frames > 1) for (let i = 8; i + 12 <= file.length; i += 12 + file.readUInt32BE(i)) {
        const chunk = file.toString("latin1", i + 4, i + 8);
        if (chunk === "acTL") loop = file.readUInt32BE(i + 12);
        if (chunk === "fcTL") delays.push(1000 * file.readUInt16BE(i + 28) / (file.readUInt16BE(i + 30) || 100));
    }
    return { about, png, frames, delays, loop, total: delays.reduce((a, b) => a + b, 0) };
}
const frameAt = ({ delays }, t) => { let n = 0; for (let sum = 0; n < delays.length - 1 && (sum += delays[n]) <= t; n++); return n; };

async function whole(p) {
    const body = readFileSync(p.path), from = at("in" + p.path.slice(p.path.lastIndexOf("."))); writeFileSync(from, body);
    const line = await timeline(body), { about } = line, moves = line.frames > 1, [W, H] = [about.autoOrient.width, about.pageHeight ?? about.autoOrient.height];
    const row = rows[p.id] = { source: [line.frames, line.total, line.loop ?? null], about: [about.space, about.hasAlpha ? 1 : 0, about.orientation ?? 1, about.icc ? 1 : 0] };
    for (const side of [360, 1000]) {
        const mine = row[side] = {}, scale = Math.min(1, side / Math.max(W, H)), box = { width: side, height: side };
        // Everybody makes the size that Kotsubu makes.
        const first = await one(from, at("k.webp"), box).catch(error => ({ error: error.code ?? error.message.slice(0, 80) })), [width, height] = first.error ? [W, H].map(v => Math.max(1, Math.round(v * scale))) : [first.width, first.height];
        const target = { width, height, about, moves, loop: line.loop }, ways = {
            k: () => timed(() => one(from, at("k.webp"), box)),
            s: () => timed(() => bySharp(from, at("s.webp"), target)),
            // Its fastest way to write WebP files
            s0: () => timed(() => bySharp(from, at("s0.webp"), { ...target, webp: { effort: 0 } })),
            // As many threads as CPUs. sharp itself takes one for each picture on most Linux systems.
            s4: () => { sharp.concurrency(availableParallelism()); return timed(() => bySharp(from, at("s4.webp"), target)).finally(() => sharp.concurrency(usual)); },
            f1: () => program(FF, ffmpegArguments(from, at("f1.webp"), { ...target, threads: 1 })),
            f: () => program(FF, ffmpegArguments(from, at("f.webp"), target)),
            // Kotsubu in a new process of Node.js for this one picture, as FFmpeg does it
            kp: () => program(process.execPath, ["bench/native-start.mjs", "kotsubu", from, at("kp.webp"), side]),
        };
        const program = async (command, args) => { const r = timedProcess(command, args, temp); if (r.error) throw new Error(r.error); return r.t; };
        const taken = Object.fromEntries(Object.keys(ways).map(id => [id, []])), results = {};
        if (first.error) taken.k.error = taken.kp.error = first.error;
        for (let n = 0; n < 7; n++) for (const id of n % 2 ? Object.keys(ways).reverse() : Object.keys(ways)) {
            const list = taken[id], inside = !/^(f|f1|kp)$/.test(id);
            if (list.error || !inside && n > (id === "kp" ? 2 : 4) || list.at(-1)?.[1] > 1500 && list.length > (inside ? 1 : 0)) continue;
            await ways[id]().then(t => list.push(t), error => { list.error = error.message.slice(0, 160); });
        }
        for (const id in taken) { const list = taken[id]; mine[id] = list.error ? { error: list.error } : { t: middle(/^[ks]/.test(id) && id !== "kp" ? list.slice(list.length > 4 ? 2 : list.length > 1 ? 1 : 0) : list) }; }
        // A still picture of an animation isn't a conversion of it.
        if (moves) for (const [id, all] of [["k", ["k", "kp"]], ["s", ["s", "s0", "s4"]], ["f", ["f", "f1"]]]) if (!mine[id].error && movesOf(readFileSync(at(id + ".webp")), await sharp(at(id + ".webp"), any).metadata())[0] === 1) for (const one of all) mine[one] = { error: "STILL" };
        for (const id of ["k", "s", "f"]) if (!mine[id].error) results[id] = readFileSync(at(id + ".webp"));
        const more = async (id, options) => { const r = timedProcess(FF, ffmpegArguments(from, at("m.webp"), { ...target, ...options }), temp); if (!r.error) { results[id] = readFileSync(at("m.webp")); mine[id] = {}; } };
        if (about.hasAlpha) await more("plain", { plain: true });
        if (moves && side === 360) await more("fd", { quality: 0 });
        for (const id in results) mine[id].bytes = results[id].length;
        if (moves) await frames(mine, results, { body, from, line, width, height, side }); else await looks(p, mine, results, { body, about, width, height });
    }
}

/** The other right way to make a picture smaller: each pixel is the mean of what is below it. sharp and FFmpeg use a Lanczos filter, and
    Kotsubu does this for PNG, GIF and TIFF files. Whoever works like the reference gets the better score, so there are two. */
function averaged({ data, info: { width: W, height: H, channels: n } }, w, h) {
    const shares = (from, to) => Array.from({ length: to }, (_, i) => { const a = i * from / to, b = (i + 1) * from / to, list = []; for (let j = Math.floor(a); j < b - 1e-9; j++) list.push([j, (Math.min(b, j + 1) - Math.max(a, j)) * to / from]); return list; });
    const across = shares(W, w), down = shares(H, h), out = Buffer.alloc(w * h * n), row = new Float64Array(W * n);
    down.forEach((lines, y) => {
        row.fill(0);
        for (const [j, part] of lines) for (let i = 0, at = j * W * n; i < row.length; i++) row[i] += part * data[at + i];
        across.forEach((list, x) => { for (let c = 0; c < n; c++) { let sum = 0; for (const [j, part] of list) sum += part * row[j * n + c]; out[(y * w + x) * n + c] = Math.round(sum); } });
    });
    return sharp(out, { raw: { width: w, height: h, channels: n } });
}

/** What a still result looks like: both scores, the mean difference of each color, and that of the transparency */
async function looks(p, mine, results, { body, about, width, height }) {
    // Every program has other fonts, and there is no right way for the colors of CMYK without a profile.
    const unfair = p.kind === "svg" && /<text\b/.test(body) || about.space === "cmyk" && !about.icc, right = await (await reduced(p, width, height)).png().toBuffer(), colors = await levels(right);
    await save(sharp(right), at("right.png")); await save(averaged(await decoded(p, width, height), width, height), at("averaged.png"));
    let clear;
    if (about.hasAlpha) {
        const density = p.kind === "svg" ? { density: Math.min(1e5, Math.max(1, 72 * Math.max(width, height) / Math.max(about.width, about.height))) } : {}, { data, info } = await sharp(body, { ...any, ...density }).autoOrient().toColourspace("srgb").ensureAlpha().raw().toBuffer({ resolveWithObject: true });
        clear = opaque(await sharp(data, { raw: { width: info.width, height: info.height, channels: 4 }, ...any }).resize(width, height, { fit: "fill" }).raw().toBuffer());
    }
    for (const [id, data] of Object.entries(results)) {
        const made = await sharp(data).metadata(); assert.deepEqual([made.width, made.height], [width, height]);
        const shown = await sharp(data).flatten({ background: "white" }).png().toBuffer();
        if (!unfair) { await save(sharp(shown), at("shown.png")); mine[id].score = await score(at("right.png"), at("shown.png")); mine[id].averaged = await score(at("averaged.png"), at("shown.png")); }
        mine[id].color = (await levels(shown)).map((v, i) => round(v - colors[i], 1));
        if (clear !== undefined) mine[id].alpha = round((made.hasAlpha ? opaque((await rgba(data)).data) : 255) - clear, 1);
    }
}
/** What stays of an animation, and the mean score of the same up to 12 moments */
async function frames(mine, results, { body, from, line, width, height, side }) {
    const count = Math.min(12, line.frames), folder = at("frames");
    if (line.png && side === 360) { mkdirSync(folder); await run(FF, [...quiet, "-i", from, "-fps_mode", "passthrough", join(folder, "%05d.png")]); }
    for (const [id, data] of Object.entries(results)) {
        const made = await timeline(data), scores = [], averages = []; mine[id].moves = [made.frames, made.total, made.loop ?? null];
        if (side !== 360) continue;
        for (let n = 0; n < count; n++) {
            const t = (n + .5) / count, a = frameAt(line, t * line.total), b = frameAt(made, t * line.total);
            const { data: raw, info } = await (line.png ? sharp(join(folder, String(a + 1).padStart(5, "0") + ".png")) : sharp(body, { page: a, ...any })).toColourspace("srgb").flatten({ background: "white" }).raw().toBuffer({ resolveWithObject: true });
            await save(sharp(raw, { raw: { width: info.width, height: info.height, channels: info.channels } }).resize(width, height, { fit: "fill" }), at("right.png"));
            await save(sharp(await sharp(data, { page: b }).flatten({ background: "white" }).png().toBuffer()), at("shown.png"));
            await save(averaged({ data: raw, info }, width, height), at("averaged.png"));
            scores.push(await score(at("right.png"), at("shown.png"))); averages.push(await score(at("averaged.png"), at("shown.png")));
        }
        const mean = list => round(list.reduce((a, b) => a + b, 0) / count); mine[id].score = mean(scores); mine[id].averaged = mean(averages); mine[id].worst = Math.min(...scores);
    }
    rmSync(folder, { recursive: true, force: true });
}

/* ---- The same pixels ---- */

const steps = { webp: [35, 50, 65, 80, 90, 95], jpeg: [40, 55, 70, 80, 88, 94], q: [2, 3, 5, 8, 12, 18, 26] }, side = Number(option("side") ?? 360);
/** As in quality.mjs */
async function small(p) {
    const file = readFileSync(p.path), options = { ...any };
    if (p.kind === "svg") { const { width, height } = await sharp(file, options).metadata(); options.density = Math.min(1e5, Math.max(1, 72 * side / Math.max(width, height))); }
    return sharp(file, options).autoOrient().resize(side, side, { fit: "inside", withoutEnlargement: true }).toColourspace("srgb").png({ compressionLevel: 6 }).toBuffer();
}
async function equal(p, lane) {
    const own = name => at(`${lane}-${name}`), png = await small(p), pixels = await rgba(png), flat = await sharp(png).flatten({ background: "white" }).png().toBuffer(), box = { width: side, height: side };
    const row = rows[p.id] = { size: [pixels.info.width, pixels.info.height], webp: {}, jpeg: {}, png: {}, lossless: {}, colors: {} }, right = await levels(flat);
    writeFileSync(own("flat.png"), flat); writeFileSync(own("full.png"), png); await save(sharp(flat), own("right.png"));
    const point = async (format, id, quality, data) => {
        await save(sharp(data), own("shown.png")); (row[format][id] ??= []).push([data.length, await score(own("right.png"), own("shown.png"))]);
        if (quality === 80 || quality === 3) row.colors[`${format} ${id}`] = (await levels(await sharp(data).png().toBuffer())).map((v, i) => round(v - right[i]));
    };
    const ours = async (from, options) => { await one(from, own("k"), { ...box, ...options }); return readFileSync(own("k")); };
    const theirs = { webp: { s: {}, sfast: { effort: 0 }, sbest: { effort: 6 } }, jpeg: { s: {}, sbest: { mozjpeg: true } } };
    for (const format of ["webp", "jpeg"]) for (const quality of steps[format]) {
        await point(format, "k", quality, await ours(own("flat.png"), { format, quality }));
        for (const [id, more] of Object.entries(theirs[format])) await point(format, id, quality, await sharp(flat).toFormat(format, { quality, ...more }).toBuffer());
    }
    // One process of FFmpeg writes all files. Its number of threads doesn't change them.
    let outputs = [], files = []; const add = (format, id, quality, args) => { const file = own(`${format}-${id}-${quality}.${format === "jpeg" ? "jpg" : format === "png" ? "png" : "webp"}`); outputs.push("-frames:v", 1, ...args, file); files.push([format, id, quality, file]); };
    for (const quality of steps.webp) { add("webp", "f", quality, ["-c:v", "libwebp", "-quality", quality]); for (const preset of ["none", "photo", "picture", "drawing"]) add("webp", "f-" + preset, quality, ["-c:v", "libwebp", "-compression_level", 6, "-preset", preset, "-quality", quality]); }
    for (const quality of steps.q) for (const colors of ["420", "444"]) add("jpeg", "f-" + colors, quality, ["-vf", `scale=out_color_matrix=bt601:out_range=full:flags=lanczos+accurate_rnd+full_chroma_int+full_chroma_inp,format=yuvj${colors}p`, "-c:v", "mjpeg", "-huffman", "optimal", "-q:v", quality]);
    await run(FF, [...quiet, "-i", own("flat.png"), ...outputs.map(String)]);
    for (const [format, id, quality, file] of files) await point(format, id, quality, readFileSync(file));
    outputs = [], files = [];
    add("png", "f", "", ["-c:v", "png"]); add("png", "fbest", "", ["-c:v", "png", "-compression_level", 9, "-pred", "mixed"]);
    add("lossless", "f", "", ["-c:v", "libwebp", "-lossless", 1]); add("lossless", "fbest", "", ["-c:v", "libwebp", "-lossless", 1, "-compression_level", 6, "-quality", 100]);
    await run(FF, [...quiet, "-i", own("full.png"), ...outputs.map(String)]);
    // Another size or other pixels: null. A pixel that nobody can see may have another color.
    const exact = async (format, id, data) => { const far = distance(await rgba(data), pixels); row[format][id] = far <= 1 ? [data.length, far] : null; };
    await exact("png", "k", await ours(own("full.png"), { format: "png" })); await exact("lossless", "k", await ours(own("full.png"), { format: "webp", quality: 80, lossless: true }));
    await exact("lossless", "ksmall", await ours(own("full.png"), { format: "webp", quality: 80, lossless: true, effort: "small" }));
    for (const [format, id, options] of [["png", "s", {}], ["png", "sbest", { compressionLevel: 9, adaptiveFiltering: true }], ["lossless", "s", { lossless: true }], ["lossless", "sbest", { lossless: true, effort: 6, quality: 100 }]]) await exact(format, id, await sharp(png).toFormat(format === "png" ? "png" : "webp", options).toBuffer());
    for (const [format, id, , file] of files) await exact(format, id, readFileSync(file));
}

/* ---- Our own options ---- */

const before = option("before"), old = step === "options" && before ? await kotsubu(before) : null;
const settings = {
    "webp/80": [{}, { effort: "fast" }, { effort: "small" }, { colors: "simple" }, { colors: "fine" }, { lossless: true }, { quality: "auto" }, { format: "auto", quality: "auto", accept: ["avif", "webp"] }], "webp/90": [{}, { effort: "fast" }, { effort: "small" }],
    "jpeg/80": [{}, { effort: "fast" }, { effort: "small" }, { colors: "simple" }, { colors: "fine" }], "jpeg/90": [{}, { colors: "simple" }], "png/100": [{}, { effort: "fast" }, { effort: "small" }],
};
async function options(p) {
    const body = readFileSync(p.path), from = at("in"); writeFileSync(from, body);
    const { about, frames } = await timeline(body), moves = frames > 1, row = rows[p.id] = { frames }, list = [];
    for (const [key, all] of Object.entries(settings)) for (const [engine, more] of [...all.map(o => [one, o]), ...old ? [[old, {}]] : []]) {
        const [format, quality] = key.split("/");
        if (moves && format === "jpeg") continue;
        list.push({ id: `${key}/${engine === old ? "before" : Object.values(more).map((v, i) => `${Object.keys(more)[i]}=${v}`)[0] ?? "default"}`, engine, options: { width: side, height: side, format, quality: Number(quality), ...more }, times: [] });
    }
    for (let n = 0; n < (moves ? 4 : 7); n++) for (const s of n % 2 ? [...list].reverse() : list) if (!s.error) await timed(async () => { s.size = await s.engine(from, at("o"), s.options); }).then(t => s.times.push(t), error => { s.error = error.code ?? error.message.slice(0, 80); });
    // Every fourth one, because it takes long: the same small picture for our writers and for libwebp, which is in sharp
    if (!moves && there.indexOf(p) % 4 === 0) {
        const png = at("small.png"); writeFileSync(png, await small(p)); const box = { width: side, height: side }, theirs = webp => () => sharp(png).webp(webp).toFile(at("o"));
        const same = { k: () => one(png, at("o"), box), s: theirs({ quality: 80 }), sbest: theirs({ quality: 80, effort: 6 }),
            "k-lossless": () => one(png, at("o"), { ...box, lossless: true }), "k-lossless-small": () => one(png, at("o"), { ...box, lossless: true, effort: "small" }), "s-lossless": theirs({ lossless: true }), "s-lossless-best": theirs({ lossless: true, quality: 100, effort: 6 }) };
        row.same = {}; const taken = Object.fromEntries(Object.keys(same).map(id => [id, []]));
        for (let n = 0; n < 7; n++) for (const id of n % 2 ? Object.keys(same).reverse() : Object.keys(same)) { if (n > 2 && taken[id].at(-1)[1] > 200) continue; taken[id].push(await timed(same[id])); row.same[id] = { bytes: statSync(at("o")).size }; }
        for (const id in taken) row.same[id].t = middle(taken[id].slice(taken[id].length > 3 ? 2 : 1));
    }
    const seen = !moves && !(p.kind === "svg" && /<text\b/.test(body)) && !(about.space === "cmyk" && !about.icc); let right;
    for (const s of list) {
        if (s.error) { row[s.id] = { error: s.error }; continue; }
        const { data, width, height } = s.size; row[s.id] = { t: middle(s.times.slice(moves ? 1 : 2)), bytes: data.length };
        if (seen && !s.id.startsWith("png")) {
            if (!right) { right = `${width}x${height}`; await save(await reduced(p, width, height), at("right.png")); }
            if (right === `${width}x${height}`) { await save(sharp(await sharp(Buffer.from(data)).flatten({ background: "white" }).png().toBuffer()), at("shown.png")); row[s.id].score = await score(at("right.png"), at("shown.png")); }
        }
    }
}

/* ---- A server ---- */

async function server() {
    const node = process.execPath, tool = "bench/native-start.mjs", list = there.filter(p => still.includes(p.group)), names = ["kotsubu", "sharp"], parse = async (...args) => JSON.parse((await run(node, [tool, ...args.map(String)], { maxBuffer: 1 << 26 })).stdout), scopeOf = process.argv.slice(3).filter(a => /^--(every|part)=/.test(a));
    const first = list.find(p => p.group === "photos") ?? list[0], start = {}, info = await sharp(first.path).metadata();
    const commands = { node: [node, ["-e", "0"]], ...Object.fromEntries(names.map(n => [n, [node, [tool, n, first.path, at("o.webp"), 360]]])), "kotsubu, warmUp": [node, [tool, "kotsubu", first.path, at("o.webp"), 360, "warm"]], ffmpeg: [FF, ffmpegArguments(first.path, at("o.webp"), { width: 360, height: Math.round(360 * info.height / info.width), about: info })], "ffmpeg -version": [FF, ["-version"]] }, taken = {};
    for (let n = 0; n < 12; n++) for (const [id, [command, args]] of Object.entries(commands)) { const r = timedProcess(command, args, temp); assert(!r.error, r.error); if (n > 1) (taken[id] ??= []).push(r.t); }
    for (const id in taken) start[id] = middle(taken[id]);
    const memory = {}, rate = {};
    for (const name of names) memory[name] = await parse("memory", name, ...scopeOf);
    for (let n = 0; n < 3; n++) for (const name of [...names, "sharp-threads", "ffmpeg"]) (rate[name] ??= []).push(await parse("rate", name, ...scopeOf));
    // What npm brings, with everything that belongs to it
    const installed = { ffmpeg: statSync(FF).size }, version = JSON.parse(readFileSync("package.json")).version;
    for (const name of ["kotsubu@" + (option("package") ? `file:${resolve(option("package"))}` : version), "sharp@" + sharp.versions.sharp]) {
        const folder = at("installed-" + name.split("@")[0]); mkdirSync(folder); writeFileSync(join(folder, "package.json"), '{"private":true}');
        await run("npm", ["install", "--no-audit", "--no-fund", name], { cwd: folder }).then(() => { installed[name.split("@")[0]] = readdirSync(join(folder, "node_modules"), { recursive: true, withFileTypes: true }).filter(f => f.isFile()).reduce((sum, f) => sum + statSync(join(f.parentPath, f.name)).size, 0); }, () => console.log(name, "is not on npm"));
    }
    return { picture: first.id, start, memory, rate, installed };
}

/* ---- The memory for one picture ---- */

/** The largest resident memory (KB) of a process that converts only this picture, three times: to the same files as in `whole` */
async function memory(p) {
    const body = readFileSync(p.path), from = at("in" + p.path.slice(p.path.lastIndexOf("."))); writeFileSync(from, body);
    const line = await timeline(body), { about } = line, moves = line.frames > 1, [W, H] = [about.autoOrient.width, about.pageHeight ?? about.autoOrient.height], row = rows[p.id] = {};
    for (const side of [360, 1000]) {
        const mine = row[side] = {}, scale = Math.min(1, side / Math.max(W, H)), first = await one(from, at("k.webp"), { width: side, height: side }).catch(error => ({ error: error.code ?? error.message.slice(0, 80) }));
        const [width, height] = first.error ? [W, H].map(v => Math.max(1, Math.round(v * scale))) : [first.width, first.height], target = { width, height, about, moves, loop: line.loop }, tool = "bench/native-start.mjs";
        const ways = {
            k: [process.execPath, [tool, "kotsubu", from, at("k.webp"), side]],
            s: [process.execPath, [tool, "sharp", from, at("s.webp"), side, JSON.stringify({ width, height, animated: moves, ...densityFor(about, Math.max(width, height)) })]],
            // One thread, as for its CPU time in `whole`, and what it does without a number
            f: [FF, ffmpegArguments(from, at("f.webp"), { ...target, threads: 1 })], f4: [FF, ffmpegArguments(from, at("f4.webp"), target)],
        };
        for (let n = 0; n < 3; n++) for (const id of n % 2 ? Object.keys(ways).reverse() : Object.keys(ways)) {
            if (mine[id]?.error) continue;
            const r = id === "k" && first.error ? first : timedProcess(...ways[id], temp);
            if (r.error) mine[id] = { error: r.error }; else (mine[id] ??= { most: [] }).most.push(r.t[2]);
        }
        for (const id in ways) if (!mine[id].error) mine[id].bytes = statSync(at(id + ".webp")).size;
    }
}

const about = { step, side, every, ...before && { before: JSON.parse(readFileSync(join(before, "../package.json"))).version }, cpu: readFileSync("/proc/cpuinfo", "utf8").match(/^model name\s*:\s*(.*)$/m)[1].trim(), cpus: availableParallelism(), absent, date: new Date().toISOString().slice(0, 10), node: process.version, sharp: sharp.versions, sharpThreads: usual, ffmpeg: (await run(FF, ["-version"])).stdout.split("\n")[0].split(" ")[2] };
if (step === "server") about.server = await server();
else if (step === "equal") { sharp.concurrency(1); await each(there.filter(p => still.includes(p.group)), availableParallelism(), equal); }
else if (step === "memory") {
    // Node.js itself is below Kotsubu and below sharp.
    about.empty = []; for (let n = 0; n < 15; n++) about.empty.push(timedProcess(process.execPath, ["-e", "0"], temp).t[2]);
    await each(there, 1, memory);
} else {
    // V8 compiles hot functions again. So all kinds come once before one counts.
    for (const p of there.filter((_, i) => i % 6 === 0)) for (const engine of [one, old].filter(Boolean)) await engine(p.path, at("warm"), { width: 360, height: 360 }).catch(() => {});
    if (step === "whole") await dot();
    await each(there, 1, { whole, options }[step]);
}
/** What a new process costs: the same way with a single pixel */
async function dot() {
    const from = at("dot.png"), list = { f1: [], f: [], kp: [], node: [] }, info = { about: { format: "png" }, width: 1, height: 1 }; await sharp({ create: { width: 1, height: 1, channels: 3, background: "red" } }).png().toFile(from);
    const commands = { f1: [FF, ffmpegArguments(from, at("o.webp"), { ...info, threads: 1 })], f: [FF, ffmpegArguments(from, at("o.webp"), info)], kp: [process.execPath, ["bench/native-start.mjs", "kotsubu", from, at("o.webp"), 360]], node: [process.execPath, ["-e", "0"]] };
    for (let n = 0; n < 12; n++) for (const id in commands) { const r = timedProcess(...commands[id], temp); assert(!r.error, r.error); if (n > 1) list[id].push(r.t); }
    about.start = Object.fromEntries(Object.entries(list).map(([id, t]) => [id, middle(t)]));
}
rmSync(temp, { recursive: true, force: true });
mkdirSync(root, { recursive: true }); writeFileSync(join(root, `native-${step}${side === 360 ? "" : side}-${part}.json`), JSON.stringify({ ...about, rows })); console.log(`${step}: ${((performance.now() - started) / 1000).toFixed(0)} s`);
process.exit(0);
