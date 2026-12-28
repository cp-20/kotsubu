// How good is the search? Plant each known mistake in the code, build the module, and see whether the search finds it:
//     node test/properties/planted.mjs [--seconds 60] [--seed 1] [--shard 1/4] [--jobs N] [--none] [--small] [--sanitize] [--only PROPERTY] [--list FILE] [--past] [WORDS...]
// The mistakes are those of native/proofs/memory/planted/ and mistakes.mjs. A mistake that only changes proofs, or gives the same module, doesn't count.
// With --past, they are only those of past.mjs. WORDS chooses those that have one of them in their description or file. --none first searches without a mistake, which must find nothing. --small prints
// the smallest examples. --sanitize uses a module that stops at wrong accesses, which is slower.
import { execFile } from "node:child_process";
import { cpSync, globSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism, tmpdir } from "node:os";
import { basename, dirname, join, relative, resolve } from "node:path";
import { parseArgs } from "node:util";
import mistakes from "./mistakes.mjs";
import past, { fixed } from "./past.mjs";

const { values, positionals: words } = parseArgs({ allowPositionals: true, options: { seconds: { type: "string", default: "60" }, seed: { type: "string", default: "1" }, shard: { type: "string", default: "1/1" },
    jobs: { type: "string", default: String(availableParallelism()) }, none: { type: "boolean" }, small: { type: "boolean" }, only: { type: "string" }, sanitize: { type: "boolean" }, list: { type: "string" }, past: { type: "boolean" } } });
const root = resolve(import.meta.dirname, "../.."), native = join(root, "native"), build = process.env.BUILD_DIR ?? join(root, "build/native"), work = mkdtempSync(join(tmpdir(), "planted-"));
const run = (command, args, options = {}) => new Promise(done => execFile(command, args, { maxBuffer: 2 ** 26, ...options }, (error, out, errors) => done({ good: !error, killed: error?.killed, code: error?.code, text: out + errors })));
const must = async (...all) => { const { good, text } = await run(...all); if (!good) throw new Error(text.slice(-2000)); return text; };

/* ---- A quick build: only the files that a mistake changes are compiled again ---- */

const link = readFileSync(join(native, "compact.sh"), "utf8"), names = text => text.split(",").map(name => name.trim());
const cold = link.match(/^for name in (.*); do/m)[1].split(" ").map(name => `svg/${name}`);
const sources = [...names(link.match(/\/\{(alpha-mask[^}]*)\}\.c/)[1]), ...names(link.match(/svg\/\{(cover[^}]*)\}\.c/)[1]).map(name => `svg/${name}`), ...cold,
    ...names(link.match(/vp8\/\{([^}]*)\}\.c/)[1]).map(name => `vp8/${name}`), "complete/codec", ...values.sanitize ? ["test/record"] : ["grow"]];
const sanitized = ["-O1", "-fsanitize=address,undefined,float-cast-overflow", "-fno-sanitize=alignment,function,vptr,pointer-overflow", "-DRECORD_REQUESTS", "-DEMSCRIPTEN_JAVASCRIPT"];
const flags = [...values.sanitize ? sanitized : ["-O2"], "-DNDEBUG", "-msimd128", "-mrelaxed-simd", `-I${join(build, "font")}`];
const objectOf = (folder, name) => join(folder, name.replaceAll("/", "_") + ".o");
/** Compile a file, and find out which files it includes. */
async function compile(from, name, folder) {
    const object = objectOf(folder, name), list = object + ".d";
    const { good, text } = await run("emcc", [...flags, "-MMD", "-MF", list, "-c", join(from, name + ".c"), "-o", object]);
    return good ? { object, uses: new Set(readFileSync(list, "utf8").replace(/^.*?:/, "").split(/[\s\\]+/).filter(Boolean).map(file => relative(from, resolve(file)))) } : { error: text };
}
const base = join(work, "base"), memory = [];
mkdirSync(base);
async function each(list, count, job) { const waiting = [...list.entries()]; await Promise.all(Array.from({ length: count }, async () => { for (let next; next = waiting.shift();) await job(next[1], next[0]); })); }
const jobs = Number(values.jobs), known = new Map();
await each(sources, jobs, async name => { const all = await compile(native, name, base); if (all.error) throw new Error(all.error); known.set(name, all); });
if (!values.sanitize) {
    const system = join(dirname((await must("readlink", ["-f", (await must("which", ["emcc"])).trim()])).trim()), "system/lib");
    cpSync(join(system, "emmalloc.c"), join(work, "emmalloc.c"));
    await must("bash", ["-c", `patch -s -f -F 0 "${work}/emmalloc.c" < "${native}/emmalloc-grow.patch"`]);
    for (const file of [join(work, "emmalloc.c"), join(system, "libc/sbrk.c")]) {
        memory.push(join(base, "memory-" + basename(file) + ".o"));
        await must("emcc", ["-O2", "-DNDEBUG", "-fno-builtin", "-c", file, "-o", memory.at(-1)]);
    }
}
/** Link these objects to a copy of dist/ in a folder. */
async function assemble(objects, folder) {
    mkdirSync(join(folder, "wasm"), { recursive: true });
    cpSync(join(root, "src/engine"), join(folder, "engine"), { recursive: true });
    const wasm = join(folder, "wasm/raster.wasm");
    if (values.sanitize) {
        await must("emcc", ["-O1", ...sanitized.slice(1, 3), "--no-entry", ...objects, "-sENVIRONMENT=node", "-sSTACK_SIZE=8388608", "-sINITIAL_MEMORY=1073741824", "-sMAXIMUM_MEMORY=4294967296", "-sMODULARIZE=1", "-sEXPORT_ES6=1",
            "-sDYNAMIC_EXECUTION=0", "-sEXPORTED_RUNTIME_METHODS=HEAPU8,HEAPU32", "-sINCOMING_MODULE_JS_API=instantiateWasm,printErr,print", "-Wl,--wrap=emscripten_resize_heap", "-sABORTING_MALLOC=0", "-sALLOW_MEMORY_GROWTH=1",
            "-sEXPORTED_FUNCTIONS=_malloc,_free,_realloc,_memalign", "-o", join(folder, "wasm/raster.mjs")]);
        return readFileSync(wasm);
    }
    await must("emcc", ["-O1", "--no-entry", ...objects, ...memory, "-sMALLOC=none", "-sSTANDALONE_WASM", "-sFILESYSTEM=0", "-sSTACK_SIZE=1048576", "-sINITIAL_MEMORY=4194304", "-sMAXIMUM_MEMORY=67108864",
        "-Wl,--wrap=emscripten_resize_heap", "-sABORTING_MALLOC=0", "-sALLOW_MEMORY_GROWTH=1", "-sEXPORTED_FUNCTIONS=_malloc,_free,_realloc,_memalign", "-o", wasm]);
    return readFileSync(wasm);
}

/** How the search ends for this module: what it found and after how many seconds, or nothing */
async function search(folder) {
    const begin = Date.now(), { good, killed, text } = await run("node", [join(import.meta.dirname, "run.mjs"), ...values.small ? [] : ["--first"], "--dist", folder, ...values.only ? ["--only", values.only] : [], "--seconds", values.seconds, "--seed", values.seed], { timeout: 1000 * values.seconds + 30000, killSignal: "SIGKILL" });
    const seconds = (Date.now() - begin) / 1000;
    return good ? undefined : { seconds, why: killed ? "it never ends" : values.small ? text.trim() : text.trim().split("\n")[0].slice(0, 170) };
}

/* ---- All mistakes ---- */

const lists = await Promise.all(globSync(join(native, "proofs/memory/planted/*.mjs")).filter(file => !file.endsWith("reasons.mjs")).sort().map(async file => (await import(file)).default));
const all = (values.past ? past : [...mistakes.map(m => ["own: " + m[0], ...m.slice(1)]), ...lists.flat()]).filter(([, file]) => !file.startsWith("proofs/")).filter(([what, file]) => !words.length || words.some(word => what.includes(word) || file.includes(word)));
const [part, parts] = values.shard.split("/").map(Number), chosen = all.filter((_, i) => i % parts === part - 1), done = [];
const right = await assemble(sources.map(name => known.get(name).object), join(work, "right"));
if (values.none) {
    const found = await search(join(work, "right"));
    if (found) { console.log(`The code without a mistake fails: ${found.why}`); process.exit(1); }
    console.log("nothing found without a mistake");
}
await each(chosen, jobs, async ([what, file, , from, to, ...others], i) => {
    // Further edits are lists. The mistakes of the proofs also have a reason and the name of a proof there.
    const folder = join(work, String(i)), copy = join(folder, "native"), edits = Object.groupBy([[file, from, to], ...others.filter(Array.isArray)], ([file]) => file), result = { what, file };
    done.push(result);
    try {
        for (const [file, list] of Object.entries(edits)) for (const [, from] of list) if (!readFileSync(join(native, file), "utf8").includes(from)) return result.kind = "has no place", result.why = from;
        const changed = sources.filter(name => Object.keys(edits).some(file => known.get(name).uses.has(file)));
        cpSync(native, copy, { recursive: true, filter: from => !/\/(proofs|node_modules|\.lake)$/.test(from) || from === native });
        // Headers for promises are there for all.
        cpSync(join(native, "proofs/memory"), join(copy, "proofs/memory"), { recursive: true, filter: from => !/\/planted/.test(from) });
        for (const [file, list] of Object.entries(edits)) writeFileSync(join(copy, file), list.reduce((text, [, from, to]) => text.replace(from, () => to), readFileSync(join(native, file), "utf8")));
        const objects = Object.fromEntries(sources.map(name => [name, known.get(name).object]));
        for (const name of changed) {
            const { object, error } = await compile(copy, name, folder);
            if (error) return result.kind = "doesn't compile";
            objects[name] = object;
        }
        if (!changed.length || right.equals(await assemble(Object.values(objects), join(folder, "dist")))) return result.kind = "changes nothing";
        const found = await search(join(folder, "dist"));
        Object.assign(result, found ? { kind: fixed.includes(what) && !found.why.includes("in examples.mjs") ? "only found by chance" : "found", ...found } : { kind: "missed" });
    } catch (error) { result.kind = "error", result.why = error.message.slice(-300); }
    finally {
        console.log(`${result.kind}${result.seconds ? ` after ${result.seconds.toFixed(1)} s` : ""}: ${what} (${file})${result.why ? `\n    ${result.why}` : ""}`);
        rmSync(folder, { recursive: true, force: true });
    }
});
rmSync(work, { recursive: true, force: true });
const counted = Object.groupBy(done, ({ kind }) => kind), found = counted.found?.length ?? 0, count = found + (counted.missed?.length ?? 0);
if (values.list) writeFileSync(values.list, JSON.stringify(done, null, 1));
const byFile = Object.groupBy(done.filter(({ kind }) => kind === "found" || kind === "missed"), ({ file }) => file);
for (const [file, list] of Object.entries(byFile).sort()) console.log(`${file}: ${list.filter(({ kind }) => kind === "found").length} of ${list.length}`);
console.log(`${found} of ${count} mistakes are found within ${values.seconds} s. ${Object.entries(counted).map(([kind, { length }]) => `${kind}: ${length}`).join(", ")}`);
// A mistake that wasn't tried must not look like one that was found, and neither one whose example doesn't find it any more
if (counted.error || counted["has no place"] || counted["only found by chance"]) process.exitCode = 1;
