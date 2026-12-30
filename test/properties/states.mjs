// Memory and state: does any file, also a damaged one, lead to a wrong access, to no end, or to memory that is never free again? Does something of one picture get into the next one?
//
//     node test/properties/states.mjs wrong|lanes|refused|again|filled [--seconds 60] [--seed 1] [--from 0] [--count N] [--jobs N] [--only KIND] [--keep FOLDER]
//
//   wrong    valid and damaged files with the sanitizers. Every block has to be free again after each conversion.
//   lanes    the same for JPEG files only, where even small ones are read at several places at once, and progressive ones in parts. Valid files give the same bytes as in the package.
//   refused  the same with requests for memory that fail: one of them, all of them, or all large ones. What comes out then has the same pixels if it has all of them.
//   again    one instance converts any files in any order, and new ones convert each of them alone: the same bytes. Some conversions are stopped in the middle, as in a Worker at its CPU limit.
//   filled   the same as again, but new blocks and the stack are full of a certain byte, which is another one in the new instance. So whatever is read before it's written gives another result.
//
// states.sh builds the modules. Each example has numbers of its own, so `--seed S --from N --count 1` repeats it, but for `again` it needs the ones before it: then --from is where a new instance began.
// What a damaged file looks like doesn't matter here.
import { spawn } from "node:child_process";
import { mkdirSync, readFileSync, writeFileSync, writeSync } from "node:fs";
import { availableParallelism } from "node:os";
import { join, resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { parseArgs } from "node:util";
import { setFlagsFromString } from "node:v8";
import { Script } from "node:vm";
import { Worker, isMainThread, workerData } from "node:worker_threads";
import { ownChance } from "../../native/test/readers/sources.mjs";
import { CLEAN, DRAW, convert, convertSvg } from "../../src/engine/core.mjs";
import { chosen } from "../../src/engine/options.mjs";
import { jpegStart } from "../../src/engine/policy.mjs";
import { nativeMovie } from "../../src/engine/sequence.mjs";

const PATIENCE = Number(process.env.PATIENCE ?? 90);                 // seconds for a conversion with the sanitizers, which are about 30 times slower

/* ---- The module with the sanitizers ---- */

async function sanitized(folder) {
    const { default: create } = await import(pathToFileURL(join(folder, "raster.mjs"))), wasm = new WebAssembly.Module(readFileSync(join(folder, "raster.wasm")));
    const state = { v: undefined, said: [], blocks: new Map(), started: 0 };
    state.start = async () => {
        state.said = [], state.blocks.clear(), state.started++;
        const hear = line => state.said.push(line);
        state.v = await create({
            instantiateWasm(imports, receive) { const instance = new WebAssembly.Instance(wasm, imports); receive(instance, wasm); return instance.exports; },
            print: hear, printErr: hear, onRequest: (block, size) => state.blocks.set(block, size), onFree: block => state.blocks.delete(block),
        });
        state.blocks.clear();
    };
    /** Do something with the module, and throw if the sanitizers say something, if it stops, or if a block is left. */
    state.run = work => {
        let result;
        try { result = work(state.v); } catch (error) {
            const [why] = state.said.filter(line => /ERROR|runtime error/.test(line)), places = state.said.filter(line => /^\s*#\d+ /.test(line)).slice(0, 8).map(line => line.trim().replace(/^(#\d+) 0x\w+ in (\S+).*/, "$1 $2"));
            throw new Error(`stops: ${why ?? error.message} ${places.join(" ") || String(error.stack).split("\n").slice(1, 6).map(line => line.trim()).join(" ")}`);
        }
        if (state.said.length) throw new Error(`says: ${state.said.slice(0, 6).join(" ")}`);
        if (state.blocks.size) throw new Error(`leaves ${state.blocks.size} blocks: ${[...state.blocks.values()].slice(0, 9).join(", ")} bytes`);
        return result;
    };
    await state.start();
    return state;
}

// Instead of the module for AVIF: a place for each frame, and nothing else
const nowhere = { HEAPU8: new Uint8Array(1 << 24), HEAPU32: new Uint32Array(8), _malloc: () => 8, _free() {}, _av_writer: (w, h) => +(4 * w * h <= 1 << 24), _av_writer_close() {}, _av_pixels: () => 0, _av_push: () => 0, _av_finish: () => 0 };

/** One conversion as in optimizer.mjs, or another way into the module: what comes out, and its status */
function through(v, file, kind, { way = "convert", careful = 0, ...options }) {
    if (!file.length) return { status: 415 };                       // identify() has refused it before.
    const { format, quality = 90, width = 0, height = 0 } = options, p = { format, quality, width, height, careful, ways: chosen(options) };
    if (kind === "svg") return convertSvg(v, file, p, way === "clean" ? CLEAN : way === "both" ? CLEAN | DRAW : DRAW);
    if (way === "movie") return nativeMovie(v, file, kind, { ...p, format: "avif" }, nowhere);
    return convert(v, kind === "jpeg" ? file.subarray(Math.max(0, jpegStart(file))) : file, kind, p);
}
const statuses = new Set([0, 400, 409, 413, 415, 422]);

/* ---- Examples ---- */

function exampleOf(random, tools, inputs, mode, only) {
    const { often, one, some } = random, kind = only ?? (mode === "lanes" ? "jpeg" : mode !== "refused" && often(1) ? "large" : undefined), source = inputs.fileFor(random, tools, kind);
    // The damage joins it with another file, mostly of the same format.
    const bad = often({ wrong: 60, lanes: 50, refused: 25, again: 45, filled: 45 }[mode]), alone = mode === "again" || mode === "filled", { file, how } = bad ? inputs.damaged(random, source, inputs.fileFor(random, tools, often(80) ? source.kind : undefined).file) : source;
    const options = inputs.optionsFor(random, alone ? undefined : one(["webp", "webp", "png", "jpeg", "baseline-jpeg", "rgba", "rgba", "avif"]), inputs.widthOf(source.file, source.kind));
    if (!alone) {
        if (often(25)) options.careful = 1;
        if (source.kind === "svg") options.way = one(["convert", "both", "clean"]);
        else if (["gif", "png", "webp"].includes(source.kind) && often(source.name === "moving" ? 25 : 4)) options.way = "movie";
    }
    return { ...source, whole: source.file, valid: !bad, how, file, options, operation: one(["convert", "convert", "convert", "convert", "optimize", "metadata"]), stopped: alone && often(6) && 1 + some(15) };
}
const about = ({ kind, name, how, file, options, operation }, mode) => `${kind} ${name}${how ? ` (${how.join(", ")})` : ""}, ${file.length} bytes, ${"wrong lanes refused".includes(mode) ? "" : operation + " "}${JSON.stringify(options)}`;

/** Files that had something of an earlier picture in their results. `filled` begins with them. */
const known = [
    // Bits in fax data that aren't a code, and the table had no zeros there
    { kind: "tiff", options: { format: "png" }, operation: "convert", file: Buffer.from("SUkqAI4AAAAAGAeidzv6XO9z4TwgBgAv////+AAcYB89//BlVH+5IIFZgAgPHPQP///4ABgHyIIjFj2Dy0rBAZ2AC/////+AABxgH4xV9VQU2uxg4IBgAgPHjFX1VBQD//wAGAfKNQTcTyyn/ggCswAX////+AAcYB9BJbRit3C+CAGdgAgPHAv////4AA8AAAEDAAEAAAAAIAAAAQEDAAEAAAAMAAAAAgEDAAEAAAABAAAAAwEDAAEAAAADAAAABgEDAAEAAAAAAAAACgEDAAEAAAABAAAAEQEEAAYAAABIAQAAEgEDAAEAAAAEAAAAFQEDAAEAAAABAAAAFgEEAAEAAAACAAAAFwEEAAYAAABgAQAAGgEFAAEAAAB4AQAAGwEFAAEAAACAAQAAJAEEAAEAAAADAAAAKAEDAAEAAAACAAAAAAAAAAgAAAAcAAAAMwAAAEgAAABiAAAAdgAAABQAAAAXAAAAFQAAABoAAAAUAAAAFwAAAEgAAAABAAAASAAAAAEAAAA=", "base64") },
];

async function search(mode, { seconds, seed, from, count, only, keep }) {
    const inputs = await import("./inputs.mjs"), { engineOf } = await import("./engine.mjs"), library = await import("../../native/test/readers/libjpeg.mjs"), tools = { maker: await engineOf(), library };
    const now = new Float64Array(new SharedArrayBuffer(16)), clock = new Worker(import.meta.filename, { workerData: { shared: now.buffer, name: `${mode}, seed ${seed},` } });
    const begin = Date.now(), end = begin + 1000 * seconds, found = new Map(), counts = {}, times = [];
    const test = await { wrong: plainTest, lanes: plainTest, refused: refusedTest, again: againTest, filled: againTest }[mode](mode, tools, seed);
    try { await test.known?.(); } catch (error) { found.set(error.message, 1), console.log(`${mode}, seed ${seed}: ${error.message}`); }
    let number = from;
    for (; number < from + count && Date.now() < end; number++) {
        const random = ownChance(`${mode} ${seed}`, number);
        let example;
        try { example = exampleOf(random, tools, inputs, mode, only); } catch (error) {
            // The writers have to work, but this isn't what the search is about.
            const why = `no file: ${error.message}`;
            if (!found.has(why)) found.set(why, 0), console.log(`${mode}, seed ${seed}, example ${number}: ${why} ${String(error.stack).split("\n")[1]?.trim()}`);
            found.set(why, found.get(why) + 1);
            await tools.maker.again();
            continue;
        }
        const start = Date.now(), of = counts[`${example.kind} ${example.name}`] ??= { valid: 0, shown: 0, damaged: 0, still: 0 };
        now[0] = number, now[1] = start;
        try {
            const shown = await test.one(example, random, number);
            of[example.valid ? "valid" : "damaged"]++;
            if (shown) of[example.valid ? "shown" : "still"]++;
        } catch (error) {
            const why = error.message, key = why.replace(/0x[0-9a-f]+|\d+/g, "N").slice(0, 160);
            found.set(key, (found.get(key) ?? 0) + 1);
            if (found.get(key) < 4) {
                const path = join(resolve(keep), `${mode}-${seed}-${number}.${example.kind}`);
                mkdirSync(resolve(keep), { recursive: true });
                writeFileSync(path, example.file), writeFileSync(path + ".json", JSON.stringify({ ...example, file: undefined, whole: undefined, why }, null, 1));
                console.log(`${mode}, seed ${seed}, example ${number}: ${about(example, mode)}: ${why.slice(0, 1500)}`);
            }
            await test.again();
        }
        now[1] = 0;
        times.push([Date.now() - start, number, example]);
        if (times.length > 5000) times.sort((a, b) => b[0] - a[0]), times.length = 5;
    }
    await clock.terminate();
    const slow = times.sort((a, b) => b[0] - a[0]).slice(0, 3).map(([ms, n, example]) => `${ms} ms for example ${n} (${about(example, mode)})`);
    console.log(`${mode}, seed ${seed}: ${number - from} examples in ${Math.round((Date.now() - begin) / 1000)} s${test.more?.() ?? ""}, ${[...found.values()].reduce((a, b) => a + b, 0)} failures of ${found.size} kinds.\n  slowest: ${slow.join("; ")}\n  valid (with a picture), damaged (with a picture): ${Object.entries(counts).map(([name, c]) => `${name}: ${c.valid} (${c.shown}), ${c.damaged} (${c.still})`).join("; ")}`);
    return found.size ? 1 : 0;
}

/* ---- wrong and lanes ---- */

async function plainTest(mode, { maker }) {
    const state = await sanitized(resolve(import.meta.dirname, "../../build/states", mode));
    return {
        async one({ file, kind, options, valid }) {
            const result = state.run(v => through(v, file, kind, options)), status = result.status ?? 0;
            if (!statuses.has(status)) throw new Error(`status ${status}`);
            if (valid && status === 422 && options.way !== "movie") throw new Error("a valid file can't be read");
            if (valid && !status && mode === "lanes" && !Buffer.from(result.data).equals(Buffer.from(maker.convert(file, options).data))) throw new Error("other bytes than in the package");
            return !status;
        },
        again: async () => { await maker.again(); await state.start(); },
        more: () => `, ${state.started} instances`,
    };
}

/* ---- refused ---- */

async function refusedTest(mode, { maker }) {
    const state = await sanitized(resolve(import.meta.dirname, "../../build/states/refused")), numbers = { all: 0, shown: 0 };
    // Only what is seen: colors behind alpha 0 don't count.
    const seen = data => { const p = new Uint32Array(data.slice().buffer); for (let i = 0; i < p.length; i++) if (p[i] < 0x1000000) p[i] = 0; return Buffer.from(p.buffer); };
    const pixels = ({ data, kind, frames }) => frames > 1 ? undefined : seen(kind === "rgba" ? data : maker.convert(data, { format: "rgba" }).data);
    return {
        async one({ file, kind, options }, random) {
            const { some } = random, attempt = (refused, larger = 0xffffffff) => state.run(v => { v._refuse_request(refused), v._refuse_larger(larger); return through(v, file, kind, options); });
            const usual = attempt(0), requests = state.v._requests(), exact = options.format === "rgba" || options.format === "png" || options.format === "webp" && options.lossless !== false && (options.quality === 100 || options.lossless === true);
            const right = !usual.status && exact && usual.data?.length && options.way !== "movie" ? pixels(usual) : undefined;
            // Early requests are the large ones.
            const tries = [[-1], [0, 2 ** (6 + some(16))], ...Array.from({ length: Math.min(8, requests) }, () => [1 + (some(2) ? some(requests) : some(Math.min(requests, 20)))])];
            for (const [refused, larger] of tries) {
                const result = attempt(refused, larger), name = larger ? `without blocks of more than ${larger} bytes` : refused < 0 ? "without any memory" : `without block ${refused} of ${requests}`;
                numbers.all++;
                if (result.status) {
                    if (!statuses.has(result.status)) throw new Error(`status ${result.status} ${name}`);
                    continue;
                }
                numbers.shown++;
                if (usual.status) throw new Error(`a picture ${name}, but status ${usual.status} with all memory`);
                if (result.width !== usual.width || result.height !== usual.height || result.frames !== usual.frames) throw new Error(`${result.width} × ${result.height} and ${result.frames} frames ${name} instead of ${usual.width} × ${usual.height} and ${usual.frames}`);
                if (right && !pixels(result).equals(right)) throw new Error(`other pixels ${name}`);
            }
            return !usual.status;
        },
        again: async () => { await maker.again(); await state.start(); },
        more: () => ` with ${numbers.all} failures of memory, ${numbers.shown} of them still with a picture`,
    };
}

/* ---- again ---- */

async function againTest(mode, tools, seed) {
    const dist = resolve(import.meta.dirname, "../../dist"), [{ createAPI }, { instantiate }, { jumps }, { factory }] = await Promise.all([...["api", "engine/instance", "engine/jumps"].map(name => pathToFileURL(join(dist, name + ".mjs"))), "../engine.mjs"].map(name => import(name)));
    const filled = mode === "filled", create = factory(filled ? new WebAssembly.Module(readFileSync(resolve(import.meta.dirname, "../../build/states/filled/raster.wasm"))) : undefined), numbers = { instances: 0, stopped: 0, filled: 0, lost: 0 };
    // The modules for AVIF and HEIC stay between conversions, too.
    const [write, read, library, heic] = ["avif-write", "avif-read", "avif-library", "heic"].map(name => new WebAssembly.Module(readFileSync(join(dist, `wasm/${name}.wasm`))));
    function fresh(byte) {
        const api = createAPI({ avif: () => instantiate(write), avifRead: () => instantiate(read), avifLibrary: () => instantiate(library, jumps), heic: () => instantiate(heic), core() {
            api.loads++, api.instance = create();
            if (filled) api.instance._fill_with(byte);
            return api.instance;
        } });
        return Object.assign(api, { loads: 0 });
    }
    const once = (api, { operation, options, file }) => api[operation](file, operation === "metadata" ? { ...options.width && { width: options.width }, ...options.height && { height: options.height } } : options).then(({ data, ...rest }) => ({ data: data && Buffer.from(data), rest: JSON.stringify(rest) }), ({ code, message }) => ({ rest: code ?? message }));
    // This timer only ends if nothing runs: then the conversion waits for something. If that comes at the second attempt, the promise was lost when the one before was stopped, as in a
    // Worker. But if one instance never gets out of it, that's a mistake.
    const patient = (api, example) => { let timer; return Promise.race([once(api, example), new Promise(done => timer = setTimeout(done, 5000))]).finally(() => clearTimeout(timer)); };
    async function run(api, example) {
        const result = await patient(api, example) ?? (numbers.lost++, await patient(api, example));
        if (!result) throw new Error("the conversion waits for something that never comes");
        return result;
    }
    const same = (a, b) => a.rest === b.rest && (a.data === b.data || a.data?.equals(b.data));
    const show = ({ data, rest }) => data ? `${data.length} bytes, ${rest}` : rest;
    setFlagsFromString("--allow-natives-syntax");
    const microtasks = new Script("%PerformMicrotaskCheckpoint()");
    /** The conversion ends in the middle, without an exception, and nobody ever waits for it again. */
    const stop = (start, ms) => new Promise(done => setImmediate(() => {
        start().catch(() => {});
        try { microtasks.runInThisContext({ timeout: ms }); } catch (error) { if (error.code !== "ERR_SCRIPT_EXECUTION_TIMEOUT") throw error; numbers.stopped++; }
        // The signal to stop can come when the script has just ended. Then it must not hit what comes next.
        setTimeout(done, 2);
    }));
    /** Fill free memory, so that whatever is read before it's written is something else than in a new instance. */
    function fill(v, { some, one }) {
        const blocks = [], size = v.HEAPU8.length;
        for (let i = 0; i < 40 && v.HEAPU8.length === size; i++) blocks.push(v._malloc(1 << 18));
        for (const at of blocks) if (at) v.HEAPU8.fill(one([0, 255, some(256)]), at, at + (1 << 18)), v._free(at);
        numbers.filled++;
    }
    // Files that take long enough to be stopped at any place
    const inputs = await import("./inputs.mjs"), long = Array.from({ length: 24 }, (_, i) => {
        const random = ownChance(`long ${seed}`, i), { file } = inputs.fileFor(random, tools, ["large", "jpeg", "photo", "photo"][i % 4]);
        return { file, options: inputs.optionsFor(random), operation: "convert" };
    });
    const others = [{ kind: "heic", name: "still", file: Buffer.from((await import("../inputs.mjs")).heic) }];
    for (let i = 0; i < 16; i++) {
        const random = ownChance(`others ${seed}`, i), { file } = inputs.fileFor(random, tools, ["png", "jpeg", "gif", "webp"][i % 4]), made = await run(fresh(0), { file, options: { format: "avif", quality: random.one([50, 90, 100]), width: random.between(1, 80) }, operation: "convert" });
        if (made.data) others.push({ kind: "avif", name: "own", file: made.data });
    }
    let old = fresh(0x5a), before = [];
    return {
        async known() {
            for (const [i, example] of filled ? known.entries() : []) {
                const [first, ...more] = await Promise.all([0, 1, 7, 90, 255].map(byte => run(fresh(byte), example)));
                if (!more.every(result => same(first, result))) throw new Error(`known file ${i} (${example.kind}) has another result in each new instance`);
            }
        },
        async one(example, random, number) {
            // AVIF takes long, so it's rare here.
            if (random.often(3)) { const { lossless, ...rest } = example.options; Object.assign(example, { options: { ...rest, format: "avif", width: Math.min(rest.width ?? 90, 90) } }); }
            if (random.often(3)) { const other = random.one(others), bad = random.often(60); Object.assign(example, other, { whole: other.file, valid: !bad, how: undefined }, bad && inputs.damaged(random, other, random.one(others).file)); }
            if (example.stopped) await stop(() => once(old, random.one(long)), example.stopped);
            // What is left only does harm in some places if it looks like the new picture: rows that seem to be the same, for example. So often the last picture is this one, before
            // its damage or with other options.
            for (let n = random.one([0, 0, 1, 1, 2]); n--;) {
                const twin = { ...example, file: random.often(50) ? example.whole : example.file, options: random.often(50) ? example.options : inputs.optionsFor(random, undefined, inputs.widthOf(example.whole, example.kind)), operation: "convert" };
                await run(old, twin);
                before.push(twin);
            }
            // White, black and clear pixels, or bytes that no picture has
            const byte = random.one([0, 255, random.some(256)]);
            if (filled) old.instance?._fill_with(byte);
            else if (old.instance && random.often(30)) fill(old.instance, random);
            const [a, b] = [await run(old, example), await run(fresh(~byte & 255), example)];
            if (!same(a, b)) {
                if (!same(b, await run(fresh(byte), example))) throw new Error("another result in each new instance");
                // Which one of the last ones is enough?
                for (const last of before.slice().reverse()) {
                    const api = fresh(~byte & 255);
                    await run(api, last);
                    const c = await run(api, example);
                    if (!same(b, c)) throw new Error(`${show(c)} after ${about(last, "again")}, but ${show(b)} alone`);
                }
                throw new Error(`${show(a)} after others, but ${show(b)} alone`);
            }
            before.push(example);
            while (before.length > 12) before.shift();
            // Now and then a new instance, so that a failure needs fewer examples before it
            if (number % 2000 === 1999) numbers.instances += old.loads, old = fresh(0x5a), before = [];
            return a.data !== undefined;
        },
        again: async () => { numbers.instances += old.loads, old = fresh(0x5a), before = []; },
        more: () => ` with ${numbers.instances + old.loads} instances, ${numbers.stopped} stopped conversions, ${numbers.filled} times other bytes in free memory, ${numbers.lost} lost promises`,
    };
}

/* ---- Start ---- */

// Nothing in the main thread can end a conversion that doesn't come back. So another thread looks at the clock.
if (!isMainThread) {
    const { shared, name } = workerData, now = new Float64Array(shared), used = () => { const { user, system } = process.cpuUsage(); return (user + system) / 1e6; };
    let last = 0, before = 0;
    setInterval(() => {
        // Only once: the example can end between two reads, and then it seems to have begun in 1970.
        const start = now[1];
        if (start !== last) last = start, before = used();
        if (!start || Date.now() - start < 1000 * PATIENCE) return;
        writeSync(1, `${name} example ${now[0]}: no end after ${PATIENCE} s, with ${(used() - before).toFixed(1)} s of CPU time\n`);
        process.kill(process.pid, "SIGKILL");
    }, 1000);
} else {
    const { values, positionals: [mode] } = parseArgs({ allowPositionals: true, options: { seconds: { type: "string", default: "60" }, seed: { type: "string", default: "1" }, from: { type: "string", default: "0" }, count: { type: "string", default: "Infinity" },
        jobs: { type: "string", default: "1" }, only: { type: "string" }, keep: { type: "string", default: "build/states/found" } } });
    const options = { ...values, seconds: +values.seconds, seed: +values.seed, from: +values.from, count: +values.count };
    if (!["wrong", "lanes", "refused", "again", "filled"].includes(mode)) throw new Error("wrong, lanes, refused, again or filled?");
    if (+values.jobs > 1) {
        // Each process has seeds of its own.
        const jobs = Math.min(+values.jobs, 4 * availableParallelism());
        const codes = await Promise.all(Array.from({ length: jobs }, (_, i) => new Promise(done => {
            const args = ["seconds", "count", "only", "keep", "from"].flatMap(name => values[name] === undefined ? [] : [`--${name}`, String(values[name])]);
            spawn(process.execPath, [import.meta.filename, mode, ...args, "--seed", String(options.seed + i)], { stdio: "inherit" }).on("close", (code, signal) => done(signal ?? code));
        })));
        process.exitCode = codes.some(Boolean) ? 1 : 0;
    } else process.exitCode = await search(mode, options);
}
