// node bench/versus.mjs times|scores [--smoke | --every=N] [--part=I/N] [NAME=PACKAGE_FOLDER ...]: Kotsubu and wasm-image-optimization
//
// Both run in local workerd, and make WebP files which fit into 360 and 1000 pixels. Nobody sets a quality for ours, so that each picture gets what it
// needs. The other one has quality 100 without a number, which is a file without losses. So it gets 70 for the times, which usually looks as good, and
// quality.mjs finds the size of its files with the same look. For animations and for the scores, it gets 80, and ours is made with that number, too.
//   times   CPU time and bytes, also of our format "auto", next to an AVIF file of the other one. Needs one CPU without other work: taskset -c 0 node bench/versus.mjs times
//   scores  SSIMULACRA2 and memory, also of ours at quality 80. Uses all CPUs.
// Each step writes STEP-I.json, and versus-join.mjs makes one file of them. With --part, several computers share the work. The times
// are only comparable from the same kind of CPU. If a step stops, the same command goes on where it was.
// More packages are other builds of Kotsubu, for the times only: the folder has their worker.mjs. Then a table at the end compares them.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { cpSync, existsSync, mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism, tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { setTimeout as sleep } from "node:timers/promises";
import sharp from "sharp";
import { bundle, worker } from "../scripts/workerd.mjs";
import { memoryWorker } from "./heap.mjs";
import { moving, pictures, present, scope } from "./pictures.mjs";
import { programs, save } from "./quality.mjs";
import { median } from "./stats.mjs";

export const widths = [360, 1000];
// ms for one conversion, then it's stopped. The scores come from a busy computer, so only the times decide who takes too long.
const longest = process.argv[2] === "times" ? 20_000 : 90_000;
const table = { widths: [128, 360, 640, 1000], formats: ["webp", "jpeg", "png"], every: 8 };

const step = process.argv[2], { smoke, every, part, parts, chosen, complete, root } = scope(), read = file => readFileSync(file, "utf8");
const others = process.argv.slice(3).filter(a => /^\w[\w.-]*=/.test(a)).map(a => a.split(/=(.*)/));

/* ---- The two Workers ---- */

// As the README recommends it. The other package has nothing like warmUp().
const kotsubu = from => `import { convert, warmUp } from ${JSON.stringify(from)};\nawait warmUp();\nexport const transform = (image, { height, format, ...options }) =>
    format === "webp-fast" ? convert(image, { ...options, height, format: "webp", effort: "fast" })
    : format === "auto" ? convert(image, { ...options, height, format, accept: ["avif", "webp"] }) : convert(image, { ...options, height, format });`;
const codes = {
    k: kotsubu("kotsubu"),
    ...Object.fromEntries(others.map(([name, folder]) => [name, kotsubu(resolve(folder, "worker.mjs"))])),
    // It gets the exact size of our result, so that both make the same number of pixels: with fit: "contain", it's often one less.
    // It would turn animations into WebP, also when somebody wants another format.
    o: `import { optimizeImage } from "wasm-image-optimization/workerd";
export const transform = (image, options) => optimizeImage({ image, ...options, animation: options.format === "webp", fit: "fill" })
    .then(r => r?.data ? r : Promise.reject(new Error("no result")));`,
};
function build(id, code) {
    const cwd = join(root, "workers", `${step}-${part}-${id}`);
    mkdirSync(cwd, { recursive: true });
    cpSync("bench/worker.mjs", join(cwd, "index.mjs"));
    writeFileSync(join(cwd, "transform.mjs"), code);
    return bundle(cwd);
}

const nameOf = pid => { try { return read(`/proc/${pid}/comm`).trim(); } catch { return ""; } }; // It may have ended meanwhile.
const children = () => read("/proc/thread-self/children").trim().split(/\s+/).filter(pid => pid && nameOf(pid) === "workerd");
let starting = Promise.resolve(); // One after another, because a new process is found by comparing the lists before and after

/** A workerd of its own for one of the builds. After an error or a time-out, a new one takes its place. */
class Runner {
    constructor(make) { this.make = make; }
    async start() {
        const turn = starting.then(async () => {
            const before = children();
            this.app = this.make();
            await this.app.ready;
            const fresh = children().filter(pid => !before.includes(pid));
            assert.equal(fresh.length, 1, "There should be exactly one new process.");
            this.pid = fresh[0];
        });
        starting = turn.catch(() => {});
        await turn;
        return this;
    }
    async stop() {
        try { process.kill(this.pid, "SIGKILL"); } catch { /* It has ended by itself. */ }
        await this.app.dispose().catch(() => {});
    }
    async again() { await this.stop(); await this.start(); }
    /** The time of workerd's main thread, seen from outside: the clock inside of a Worker stands still. */
    used() { return Number(read(`/proc/${this.pid}/schedstat`).split(" ")[0]) / 1e6; }
    /** { ms, data, size } or { error }. The clock in ms begins when the request is sent. */
    async send(body, path) {
        const before = this.used(), limit = new AbortController();
        const answer = this.app.dispatchFetch("http://localhost/" + path, { method: "POST", body }).then(async response => {
            const data = Buffer.from(await response.arrayBuffer());
            return response.status === 200 ? { data, size: response.headers.get("x-size"), type: response.headers.get("content-type").replace("image/", ""), memory: Number(response.headers.get("x-linear-bytes")) } : { error: String(data).slice(0, 80) || "HTTP " + response.status };
        }, error => ({ error: "CRASH: " + String(error.message).slice(0, 60) })).catch(error => ({ error: "CRASH: " + String(error.message).slice(0, 60) }));
        const result = await Promise.race([answer, sleep(longest, { error: "TIMEOUT" }, { signal: limit.signal }).catch(() => {})]);
        limit.abort();
        if (result.error) return result;
        return { ...result, ms: this.used() - before };
    }
    /** An error only counts if a new process has it, too: earlier pictures can leave too little memory. */
    async convert(body, path, warm) {
        const first = await this.send(body, path);
        if (!first.error) return first;
        await this.again();
        if (first.error === "TIMEOUT") { await warm?.(this); return first; }
        const second = await this.send(body, path);
        if (second.error) await this.again();
        await warm?.(this);
        return { ...second, fresh: true };
    }
}

/** An AVIF file of the other package with this quality looks about as good as ours with "auto". Its time hardly depends on it. */
const avifLike = 55;
/** And a still WebP file. The time grows with the quality: from 50 to 80 by a fifth. */
const webpLike = 70;
const round = (n, digits) => +n.toFixed(digits);
const target = (format, width, quality = "auto") => `${format}/${quality}/${width}/${width}`;

/** Our result says which size is right for the picture, and both make the same one. Without a result, the picture itself says it. */
async function sizeOf(p, width, ours) {
    if (ours.size) return ours.size.replace("x", "/");
    const info = await sharp(p.path, { limitInputPixels: false }).metadata().catch(() => null);
    if (!info) return `${width}/${width}`;
    const [w, h] = [info.autoOrient.width, info.pageHeight && !(info.orientation > 4) ? info.pageHeight : info.autoOrient.height];
    const scale = Math.min(1, width / Math.max(w, h));
    return `${Math.max(1, Math.round(w * scale))}/${Math.max(1, Math.round(h * scale))}`;
}

/* ---- Times ---- */

/** Results that an earlier run of the same Workers has left, and a function that keeps the new ones */
function unfinished(builds) {
    const digest = data => createHash("sha256").update(data).digest("hex"), file = join(root, `${step}-${part}.unfinished.json`);
    const key = digest(JSON.stringify([smoke, every, parts, read("bench/versus.mjs"), Object.entries(builds).map(([id, { modules }]) => [id, modules.map(m => digest(readFileSync(m.path)))])]));
    const before = existsSync(file) ? JSON.parse(read(file)) : {}, rows = before.key === key ? before.rows : {};
    // First under another name: half a file would stop every later run
    const keep = () => { writeFileSync(`${file}.new`, JSON.stringify({ key, rows })); renameSync(`${file}.new`, file); };
    return { rows, keep, done: () => rmSync(file, { force: true }) };
}

async function times(list, tables) {
    const cpus = read("/proc/self/status").match(/Cpus_allowed_list:\s*(\S+)/)[1];
    assert.match(cpus, /^\d+$/, "The times need one CPU: taskset -c 0 node bench/versus.mjs times");
    const builds = Object.fromEntries(Object.entries(codes).map(([id, code]) => [id, build(id, code)])), lite = build("lite", kotsubu("kotsubu/lite")), engines = Object.keys(builds);
    const empty = build("empty", "export const transform = image => ({ data: image });");
    const sizes = { k: builds.k.bytes, kLite: lite.bytes, o: builds.o.bytes }, first = [];
    // What a new process needs before the first request, also with a Worker that converts nothing: workerd itself takes most of that.
    const start = { k: [], o: [], empty: [] };
    for (let n = 0; n < (smoke ? 1 : 7); n++) for (const [id, made] of [["k", builds.k], ["o", builds.o], ["empty", empty]]) {
        const runner = await new Runner(() => worker(made)).start();
        start[id].push(round(runner.used(), 1));
        await runner.stop();
    }
    // The first conversion of a new process also pays for everything that happens only once.
    for (const p of list.filter(p => p.kind === "jpeg").slice(0, smoke ? 1 : 5)) for (const id of ["k", "o"]) {
        const runner = await new Runner(() => worker(builds[id])).start(), body = readFileSync(p.path);
        await runner.send(body, "none/0/1/1");
        const r = await runner.send(body, target("webp", 360, id === "o" ? webpLike : "auto"));
        if (!r.error) first.push({ id: p.id, engine: id, ms: round(r.ms, 3) });
        await runner.stop();
    }
    const running = {};
    for (const id of engines) running[id] = await new Runner(() => worker(builds[id])).start();
    // V8 compiles hot functions again. So each process converts some pictures of all kinds before one counts.
    const some = list.filter((p, i) => i % Math.ceil(list.length / 24) === 0 && p.kind !== "gif" && (p.width ?? 0) * (p.height ?? 0) < 3e6);
    const warm = async runner => { for (const p of some) if ((await runner.send(readFileSync(p.path), target("webp", 360, 80))).error) await runner.again(); };
    for (const runner of Object.values(running)) await warm(runner);

    // While one of them converts, the other one's data leaves the caches. So both run in turns (k o o k k o …), three or more in a
    // circle, because there and back the first and the last one would follow themselves more often. And ours never goes on alone: when the other package has converted a slow picture often enough, it converts this one in between.
    const photo = readFileSync((list.find(p => p.group === "photos") ?? some[0]).path);
    /** { engine: { bytes, size, type, ms: the median time, n: how many times count } or { error } }. With format "auto", the other package
        writes an AVIF file, or converts another picture in between if `alone`. */
    async function both(p, format, width, most, alone = false) {
        const body = readFileSync(p.path), result = {}, taken = {}, rounds = smoke ? 2 : most, auto = format === "auto";
        const ours = await running.k.convert(body, target(format === "webp-fast" ? "webp" : format, width), warm);
        const size = await sizeOf(p, width, ours), path = target(format, width), theirs = auto ? `avif/${avifLike}/${size}` : `${format.replace("-fast", "")}/${format.startsWith("webp") && !moving.includes(p.group) ? webpLike : 80}/${size}`;
        if (alone) result.o = { error: "NOT ASKED" };
        for (let n = 0; n < rounds; n++) for (const id of engines.length > 2 ? engines.map((_, i) => engines[(i + n) % engines.length]) : n % 2 ? engines.toReversed() : engines) {
            const mine = taken[id] ??= [], last = mine.at(-1) ?? 0;
            // The first conversion doesn't count. Long ones need fewer repetitions.
            if (result[id]?.error || n >= (last > 2000 ? 2 : last > 300 ? 3 : last > 60 ? 5 : rounds)) { if (id === "o") await running.o.send(photo, target("webp", 360, 80)); continue; }
            const r = await running[id].convert(body, id === "o" ? theirs : path, warm);
            if (r.error) { result[id] = { error: r.error }; continue; }
            if (n && !r.fresh) mine.push(r.ms); else if (!n) mine.push(NaN);
            result[id] = { bytes: r.data.length, size: r.size, type: r.type };
        }
        for (const id of engines) {
            const counted = (taken[id] ?? []).filter(ms => ms === ms);
            if (!result[id].error) result[id].ms = round(median(counted), 3), result[id].n = counted.length;
        }
        return result;
    }
    const { rows, keep, done } = unfinished(builds), started = performance.now();
    for (const [i, p] of list.entries()) {
        if (rows[p.id]) continue;
        const row = {};
        for (const width of widths) row[width] = await both(p, "webp", width, 9);
        if (!others.length) {
            row[360].fast = (await both(p, "webp-fast", 360, 7)).k;
            // The other package writes AVIF files only as still pictures. Ours can be animations.
            const { k, o } = await both(p, "auto", 360, 7, moving.includes(p.group));
            row[360].auto = k; if (!moving.includes(p.group)) row[360].avif = o;
            row[1000].auto = (await both(p, "auto", 1000, 7, true)).k;
        }
        // Animations stay WebP files, because the other package only writes a first frame as JPEG or PNG.
        if (tables.has(p.id) && !others.length) for (const width of table.widths) for (const format of table.formats) {
            if (format === "webp" && widths.includes(width) || format !== "webp" && moving.includes(p.group)) continue;
            (row.table ??= {})[`${width} ${format}`] = await both(p, format, width, 6);
        }
        rows[p.id] = row;
        if (i % 10 === 9 || i === list.length - 1) keep(), console.log(`${i + 1} of ${list.length} pictures, ${((performance.now() - started) / 1000).toFixed(0)} s`);
    }
    for (const runner of Object.values(running)) await runner.stop();
    done();
    // What the smoke test is for
    if (smoke) for (const p of list) for (const width of widths) assert(!rows[p.id][width].k.error && !rows[p.id][width].auto?.error, `Kotsubu did not convert ${p.id} to ${width} pixels: ${rows[p.id][width].k.error ?? rows[p.id][width].auto.error}`);
    for (const [name] of others) for (const width of widths) {
        console.log(`\nOurs as a part of ${name} at ${width} pixels: medians of the times, and all bytes together`);
        for (const [group, own] of Object.entries(Object.groupBy(list, p => p.group))) {
            const both = own.map(p => rows[p.id][width]).filter(r => !r.k.error && !r[name].error), sum = id => both.reduce((n, r) => n + r[id].bytes, 0);
            if (both.length) console.log(`${group.padEnd(14)}${String(both.length).padStart(4)}  time ${median(both.map(r => r.k.ms / r[name].ms)).toFixed(3)}  bytes ${(sum("k") / sum(name)).toFixed(3)}`);
        }
    }
    return { worker: sizes, start, first, rows };
}

/* ---- Scores ---- */

const backgroundOf = svg => svg.toString().match(/<svg\s[^>]*?[\s;"']background(?:-color)?\s*:\s*([^;"']+)/)?.[1];

/** The picture in this size, made by libvips from all pixels and in front of white: what both results are compared with. The pixels
    have to be there before the reduction. Otherwise, sharp lets libjpeg reduce a large file roughly, also with fastShrinkOnLoad: false.
    A drawing is drawn 8 times as large and then reduced like a photo, because librsvg loses thin lines when it draws small. With 16
    times, almost nothing changes any more. */
export async function reduced(p, w, h) {
    const { data, info } = await decoded(p, w, h);
    return sharp(data, { raw: { width: info.width, height: info.height, channels: info.channels }, limitInputPixels: false }).resize(w, h, { fit: "fill", kernel: "lanczos3" });
}
/** All pixels of a picture on its background. A drawing is 8 times as large as the result. */
export async function decoded(p, w, h) {
    const file = readFileSync(p.path), options = { limitInputPixels: false };
    let behind = "white";
    if (p.kind === "svg") {
        // The size of a file in centimeters or inches grows with the square of the density, and that of others in proportion to it.
        const large = 8 * Math.max(w, h), sizeAt = async density => { const { width, height } = await sharp(file, { ...options, density }).metadata(); return Math.max(width, height); };
        const right = density => Math.min(1e5, Math.max(1, density));
        options.density = right(72 * large / await sizeAt(72));
        options.density = right(options.density * Math.sqrt(large / await sizeAt(options.density)));
        behind = backgroundOf(file) ?? behind;
    }
    return sharp(file, options).autoOrient().toColourspace("srgb").flatten({ background: behind }).raw().toBuffer({ resolveWithObject: true });
}

/** [frames, milliseconds, repetitions]. libvips only reads the first frame of an animated PNG file, so its chunk acTL gives the number. */
export function movesOf(file, { format, pages = 1, delay = [], loop }) {
    if (format === "png") for (let at = 8, type; at + 16 <= file.length && type !== "IDAT"; at += 12 + file.readUInt32BE(at)) {
        type = file.toString("latin1", at + 4, at + 8);
        if (type === "acTL") return [file.readUInt32BE(at + 8)];
    }
    return [pages, delay.reduce((a, b) => a + b, 0), loop];
}

async function scores(list) {
    const { execFile } = await import("node:child_process"), run = (await import("node:util")).promisify(execFile);
    const tools = await programs(), temp = mkdtempSync(join(process.env.TMPDIR ?? tmpdir(), "kotsubu-versus-")), started = performance.now();
    const builds = { k: build("k", codes.k), o: build("o", codes.o) }, { rows, keep, done } = unfinished(builds);
    sharp.concurrency(1); sharp.cache(false);
    // Three at once, because the other package can take 2 GB for one animation.
    const queue = list.filter(p => !rows[p.id]);
    async function helper(number) {
        const running = { k: await new Runner(() => worker(builds.k)).start(), o: await new Runner(() => worker(builds.o)).start() };
        const reference = join(temp, `${number}-reference.png`), result = join(temp, `${number}-result.png`);
        for (let p; (p = queue.shift());) {
            const row = {}, body = readFileSync(p.path), moves = moving.includes(p.group);
            const about = await sharp(body, { limitInputPixels: false }).metadata();
            Object.assign(row, { input: body.length, w: about.autoOrient.width, h: about.pageHeight ?? about.autoOrient.height });
            for (const width of widths) {
                const mine = row[width] = { k: {}, o: {} }, ours = await running.k.convert(body, target("webp", width));
                const size = await sizeOf(p, width, ours), theirs = await running.o.convert(body, "webp/80/" + size);
                for (const [id, r, path] of [["k", ours, target("webp", width)], ["o", theirs, "webp/80/" + size]]) {
                    if (r.error) { mine[id].error = r.error; continue; }
                    mine[id].bytes = r.data.length; mine[id].size = r.size;
                    // Memory only grows, so each picture gets a new process.
                    const probe = await new Runner(() => memoryWorker(builds[id])).start(), m = await probe.send(body, path);
                    if (!m.error) mine[id].memory = m.memory;
                    await probe.stop();
                    if (moves) {
                        mine[id].moves = movesOf(r.data, await sharp(r.data, { limitInputPixels: false }).metadata());
                    }
                }
                const same = await running.k.convert(body, target("webp", width, 80));
                mine.k80 = same.error ? { error: same.error } : { bytes: same.data.length };
                if (moves) { mine.moves = movesOf(body, about); continue; }
                // librsvg draws text with other fonts than Kotsubu, and the score would only be about that.
                // And nobody knows the right colors of a CMYK file without a profile.
                if (ours.error && theirs.error || p.kind === "svg" && /<text\b/.test(body) || about.space === "cmyk" && !about.icc) continue;
                const { width: w, height: h } = await sharp((ours.error ? theirs : ours).data).metadata();
                await save(await reduced(p, w, h), reference);
                const score = async data => {
                    const info = await sharp(data).metadata();
                    assert.deepEqual([info.width, info.height], [w, h], `${p.id}: the two results have different sizes`);
                    await save(sharp(data).flatten({ background: "white" }), result);
                    const value = Number((await run(join(tools, "ssimulacra2"), [reference, result])).stdout);
                    assert(Number.isFinite(value), "SSIMULACRA2 gave no number");
                    return value;
                };
                if (!ours.error) mine.k.score = round(await score(ours.data), 2);
                if (!same.error) mine.k80.score = round(await score(same.data), 2);
                assert(!smoke || mine.k.score > 40, `${p.id}: our result at ${width} pixels has a score of only ${mine.k.score}`);
                if (theirs.error) continue;
                mine.o.score = round(await score(theirs.data), 2);
            }
            rows[p.id] = row;
            const count = Object.keys(rows).length;
            if (count % 10 === 0 || !queue.length) keep(), console.log(`${count} of ${list.length} pictures, ${((performance.now() - started) / 1000).toFixed(0)} s`);
        }
        for (const runner of Object.values(running)) await runner.stop();
    }
    try { await Promise.all(Array.from({ length: Math.min(3, availableParallelism()) }, (_, i) => helper(i))); } finally { rmSync(temp, { recursive: true, force: true }); }
    done();
    return { rows };
}

if (import.meta.main) {
    assert(["times", "scores"].includes(step), "times or scores?");
    const { there, absent } = present(chosen), tables = new Set(Object.values(Object.groupBy(pictures, p => p.group)).flatMap(own => own.filter((_, i) => i % table.every === 0)).map(p => p.id));
    mkdirSync(root, { recursive: true });
    const result = await (step === "times" ? times(there, tables) : scores(there));
    const cpu = read("/proc/cpuinfo").match(/^model name\s*:\s*(.*)$/m)[1].trim(), builds = Object.fromEntries(others);
    writeFileSync(join(root, `${step}-${part}.json`), JSON.stringify({ step, date: new Date().toISOString().slice(0, 10), cpu, complete, part, parts, absent, builds, ...result }));
    rmSync(join(root, "workers"), { recursive: true, force: true });
    process.exit(0);
}
