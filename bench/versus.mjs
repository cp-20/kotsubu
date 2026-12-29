// node bench/versus.mjs times|scores [--every=N] [--part=I/N]: Kotsubu and wasm-image-optimization with all public pictures
//
// Both run in local workerd, and make WebP files at quality 80 which fit into 360 and 1000 pixels.
//   times   CPU time and bytes. Needs one CPU without other work: taskset -c 0 node bench/versus.mjs times
//   scores  SSIMULACRA2, memory, and the bytes that the other package needs for our score. Uses all CPUs.
// Each step writes bench/local/versus/STEP-I.json, and versus-join.mjs makes one file of them. With
// --part, several computers share the work. The times are only comparable from the same kind of CPU.
import assert from "node:assert/strict";
import { cpSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism, tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { setTimeout as sleep } from "node:timers/promises";
import sharp from "sharp";
import { bundle, worker } from "../scripts/workerd.mjs";
import { memoryWorker } from "./heap.mjs";
import { everything } from "./pictures.mjs";
import { programs, save } from "./quality.mjs";

export const widths = [360, 1000];
// ms for one conversion, then it's stopped. The scores come from a busy computer, so only the times decide who takes too long.
const longest = process.argv[2] === "times" ? 20_000 : 90_000;
const table = { widths: [128, 360, 640, 1000], formats: ["webp", "jpeg", "png"], every: 8 };

const step = process.argv[2], option = name => process.argv.find(a => a.startsWith(`--${name}=`))?.slice(name.length + 3);
const every = Number(option("every") ?? 1), [part, parts] = (option("part") ?? "1/1").split("/").map(Number);
const root = resolve("bench/local/versus"), read = file => readFileSync(file, "utf8");

/* ---- The two Workers ---- */

const codes = {
    // As the README recommends it. The other package has nothing like warmUp().
    k: `import { convert, warmUp } from "kotsubu";\nawait warmUp();\nexport const transform = (image, { height, format, ...options }) =>
    format === "webp-fast" ? convert(image, { ...options, height, format: "webp", effort: "fast" }) : convert(image, { ...options, height, format });`,
    // It gets the exact size of our result, so that both make the same number of pixels: with fit: "contain", it's often one less.
    // It would turn animations into WebP, also when somebody wants another format.
    o: `import { optimizeImage } from "wasm-image-optimization/workerd";
export const transform = (image, options) => optimizeImage({ image, ...options, animation: options.format === "webp", fit: "fill" })
    .then(r => r?.data ? r : Promise.reject(new Error("no result")));`,
};
function build(id, code) {
    const cwd = join(root, "workers", `${step}-${id}`);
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
            return response.status === 200 ? { data, size: response.headers.get("x-size"), memory: Number(response.headers.get("x-linear-bytes")) } : { error: String(data).slice(0, 80) || "HTTP " + response.status };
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

const median = v => { const s = [...v].sort((a, b) => a - b), n = s.length; return n ? (s[n - 1 >> 1] + s[n >> 1]) / 2 : undefined; };
const round = (n, digits) => +n.toFixed(digits);
const target = (format, width, quality = 80) => `${format}/${quality}/${width}/${width}`;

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

async function times(list, tables) {
    const cpus = read("/proc/self/status").match(/Cpus_allowed_list:\s*(\S+)/)[1];
    assert.match(cpus, /^\d+$/, "The times need one CPU: taskset -c 0 node bench/versus.mjs times");
    const builds = { k: build("k", codes.k), o: build("o", codes.o) }, lite = build("lite", codes.k.replace('"kotsubu"', '"kotsubu/lite"'));
    const sizes = { k: builds.k.bytes, kLite: lite.bytes, o: builds.o.bytes }, first = [];
    // The first conversion of a new process also pays for everything that happens only once.
    for (const p of list.filter(p => p.kind === "jpeg").slice(0, 5)) for (const id of ["k", "o"]) {
        const runner = await new Runner(() => worker(builds[id])).start(), body = readFileSync(p.path), started = runner.used();
        await runner.send(body, "none/0/1/1");
        const r = await runner.send(body, target("webp", 360));
        if (!r.error) first.push({ id: p.id, engine: id, ms: round(r.ms, 3), started: round(started, 1) });
        await runner.stop();
    }
    const running = { k: await new Runner(() => worker(builds.k)).start(), o: await new Runner(() => worker(builds.o)).start() };
    // V8 compiles hot functions again. So each process converts some pictures of all kinds before one counts.
    const some = list.filter((p, i) => i % Math.ceil(list.length / 24) === 0 && p.kind !== "gif" && (p.width ?? 0) * (p.height ?? 0) < 3e6);
    const warm = async runner => { for (const p of some) if ((await runner.send(readFileSync(p.path), target("webp", 360))).error) await runner.again(); };
    for (const runner of Object.values(running)) await warm(runner);

    // While one of them converts, the other one's data leaves the caches. So both run in turns (k o o k k o …), and neither ever goes on
    // alone: when the other package has converted a slow picture often enough, it converts this one in between.
    const photo = readFileSync((list.find(p => p.group === "photos") ?? some[0]).path);
    /** The median times of our conversion and the other one */
    async function both(p, format, width, most) {
        const body = readFileSync(p.path), result = {}, taken = {}, engines = ["k", "o"];
        const ours = await running.k.convert(body, target(format === "webp-fast" ? "webp" : format, width), warm);
        const size = await sizeOf(p, width, ours), paths = { k: target(format, width), o: `${format.replace("-fast", "")}/80/${size}` };
        for (let n = 0; n < most; n++) for (const id of n % 2 ? engines.toReversed() : engines) {
            const mine = taken[id] ??= [], last = mine.at(-1) ?? 0;
            // The first conversion doesn't count. Long ones need fewer repetitions.
            if (result[id]?.error || n >= (last > 2000 ? 2 : last > 300 ? 3 : last > 60 ? 5 : most)) { if (id === "o") await running.o.send(photo, target("webp", 360)); continue; }
            const r = await running[id].convert(body, paths[id], warm);
            if (r.error) { result[id] = { error: r.error }; continue; }
            if (n && !r.fresh) mine.push(r.ms); else if (!n) mine.push(NaN);
            result[id] = { bytes: r.data.length, size: r.size };
        }
        for (const id of engines) {
            const counted = taken[id].filter(ms => ms === ms);
            if (!result[id].error) result[id].ms = round(median(counted) ?? NaN, 3), result[id].n = counted.length;
        }
        return result;
    }
    const rows = {}, started = performance.now();
    for (const [i, p] of list.entries()) {
        const row = rows[p.id] = {};
        for (const width of widths) row[width] = await both(p, "webp", width, 9);
        row[360].fast = (await both(p, "webp-fast", 360, 7)).k;
        // Animations stay WebP files, because the other package only writes a first frame as JPEG or PNG.
        if (tables.has(p.id)) for (const width of table.widths) for (const format of table.formats) {
            if (format === "webp" && widths.includes(width) || format !== "webp" && ["recordings", "small"].includes(p.group)) continue;
            (row.table ??= {})[`${width} ${format}`] = await both(p, format, width, 6);
        }
        if (i % 10 === 9 || i === list.length - 1) console.log(`${i + 1} of ${list.length} pictures, ${((performance.now() - started) / 1000).toFixed(0)} s`);
    }
    for (const runner of Object.values(running)) await runner.stop();
    return { worker: sizes, first, rows };
}

/* ---- Scores ---- */

const backgroundOf = svg => svg.toString().match(/<svg\s[^>]*?[\s;"']background(?:-color)?\s*:\s*([^;"']+)/)?.[1];

/** The picture in this size, made by libvips from all pixels and in front of white: what both results are compared with */
async function reduced(p, w, h) {
    const file = readFileSync(p.path), options = { limitInputPixels: false };
    let behind = "white";
    if (p.kind === "svg") {
        const info = await sharp(file, options).metadata();
        options.density = Math.min(1e5, Math.max(1, 72 * Math.max(w, h) / Math.max(info.width, info.height)));
        behind = backgroundOf(file) ?? behind;
    }
    return sharp(file, options).autoOrient().resize(w, h, { fit: "fill", kernel: "lanczos3", fastShrinkOnLoad: false }).toColourspace("srgb").flatten({ background: behind });
}

async function scores(list) {
    const { execFile } = await import("node:child_process"), run = (await import("node:util")).promisify(execFile);
    const tools = await programs(), temp = mkdtempSync(join(process.env.TMPDIR ?? tmpdir(), "kotsubu-versus-")), rows = {}, started = performance.now();
    const builds = { k: build("k", codes.k), o: build("o", codes.o) };
    sharp.concurrency(1); sharp.cache(false);
    // Three at once, because the other package can take 2 GB for one animation.
    const queue = [...list];
    async function helper(number) {
        const running = { k: await new Runner(() => worker(builds.k)).start(), o: await new Runner(() => worker(builds.o)).start() };
        const reference = join(temp, `${number}-reference.png`), result = join(temp, `${number}-result.png`);
        for (let p; (p = queue.shift());) {
            const row = rows[p.id] = {}, body = readFileSync(p.path), moving = ["recordings", "small"].includes(p.group);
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
                    if (moving) {
                        const { pages = 1, delay = [], loop } = await sharp(r.data, { limitInputPixels: false }).metadata();
                        mine[id].moves = [pages, delay.reduce((a, b) => a + b, 0), loop];
                    }
                }
                if (moving) { const { pages = 1, delay = [], loop } = await sharp(body, { limitInputPixels: false }).metadata(); mine.moves = [pages, delay.reduce((a, b) => a + b, 0), loop]; continue; }
                if (ours.error && theirs.error) continue;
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
                if (theirs.error) continue;
                const at = new Map([[80, [theirs.data.length, await score(theirs.data)]]]);
                mine.o.score = round(at.get(80)[1], 2);
                if (ours.error) continue;
                // The bytes of the other package at our score: look for the two qualities around it, and take the point between them.
                const look = async q => { if (!at.has(q)) { const r = await running.o.convert(body, `webp/${q}/${size}`); at.set(q, r.error ? null : [r.data.length, await score(r.data)]); } return at.get(q); };
                const goal = mine.k.score, up = at.get(80)[1] < goal;
                let low = up ? 80 : undefined, high = up ? undefined : 80;
                for (const q of up ? [88, 94, 97, 99] : [68, 52, 36, 20, 8, 1]) {
                    const r = await look(q); if (!r) break;
                    if (r[1] < goal) low = q; else high = q;
                    if (low !== undefined && high !== undefined) break;
                }
                if (low !== undefined && high !== undefined) {
                    while (high - low > 2) { const q = low + high >> 1, r = await look(q); if (!r) break; if (r[1] < goal) low = q; else high = q; }
                    const [b0, s0] = at.get(low), [b1, s1] = at.get(high), t = (goal - s0) / (s1 - s0);
                    mine.same = Math.round(Math.exp(Math.log(b0) + t * (Math.log(b1) - Math.log(b0))));
                } else if (up) { const r = await look(100); if (r && r[1] >= goal) mine.same = r[0]; else mine.never = [...at].filter(([, r]) => r).reduce((m, [, r]) => Math.max(m, r[1]), -Infinity); }
                else mine.always = true;
                mine.tried = [...at].filter(([, r]) => r).map(([q, [b, s]]) => [q, b, round(s, 2)]).sort((a, b) => a[0] - b[0]);
            }
            const done = Object.keys(rows).length;
            if (done % 10 === 0 || !queue.length) console.log(`${done} of ${list.length} pictures, ${((performance.now() - started) / 1000).toFixed(0)} s`);
        }
        for (const runner of Object.values(running)) await runner.stop();
    }
    try { await Promise.all(Array.from({ length: Math.min(3, availableParallelism()) }, (_, i) => helper(i))); } finally { rmSync(temp, { recursive: true, force: true }); }
    return { rows };
}

if (import.meta.main) {
    assert(["times", "scores"].includes(step), "times or scores?");
    const counts = {}, seen = p => counts[p.group] = (counts[p.group] ?? -1) + 1;
    const numbered = everything().map(p => [p, seen(p)]), tables = new Set(numbered.filter(([, i]) => i % table.every === 0).map(([p]) => p.id));
    const mine = numbered.filter(([, i]) => i % every === 0).map(([p]) => p).filter((_, i) => i % parts === part - 1);
    // fetch.mjs says why a file is missing. The others still get their numbers.
    const list = mine.filter(p => existsSync(p.path)), absent = mine.filter(p => !existsSync(p.path)).map(p => p.id);
    if (absent.length) console.log("Without a file:", absent.join(", "));
    mkdirSync(root, { recursive: true });
    const result = await (step === "times" ? times(list, tables) : scores(list));
    writeFileSync(join(root, `${step}-${part}.json`), JSON.stringify({ step, date: new Date().toISOString().slice(0, 10), cpu: read("/proc/cpuinfo").match(/^model name\s*:\s*(.*)$/m)[1].trim(), every, part, parts, absent, ...result }));
    rmSync(join(root, "workers"), { recursive: true, force: true });
    process.exit(0);
}
