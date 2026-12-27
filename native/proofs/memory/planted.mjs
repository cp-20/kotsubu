// Would the proofs notice a mistake? The lists in planted/ have some for the code, and for the programs that say what is right (vp8.h, vp8-modes.h,
// vp8-header.h, jpeg-scan.h and jpeg-waves.h). Each one is planted in a copy of the sources of its own. There, prove.mjs has to refuse the function because a promise
// isn't kept, and for a program, Lean has to refuse that it is the one of the definition. Some are for prove.sh, which looks at the compiled code.
// That only means something if the same check accepts everything without a mistake. So each run begins with that. Results of earlier proofs of exactly
// the same program count there, like for prove.mjs, also those in other folders with --also. In the same way, a mistake that was refused before doesn't
// run again. These results are in build/native/planted/.
//     node native/proofs/memory/planted.mjs [--lean | --compiled] [--shard 1/4] [--jobs N] [--also FOLDER] [WORDS...]
//     node native/proofs/memory/planted.mjs --places
// --lean takes the mistakes in the programs, which need Lean, --compiled those for prove.sh, which needs Emscripten, and otherwise it takes all the others. WORDS chooses those that have one of them in
// their description, file or function. --places only looks whether each mistake still has its place in the code, which takes no time.
import { execFile } from "node:child_process";
import { createHash } from "node:crypto";
import { cpSync, existsSync, globSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism, totalmem } from "node:os";
import { basename, dirname, join, resolve } from "node:path";
import { parseArgs } from "node:util";
import bmp from "./planted/bmp.mjs";
import compiledOnes from "./planted/compiled.mjs";
import deflate from "./planted/deflate.mjs";
import frames, { programs as framePrograms } from "./planted/frames.mjs";
import gif, { programs as gifPrograms } from "./planted/gif.mjs";
import lanes from "./planted/jpeg-lanes.mjs";
import jpegPrograms from "./planted/jpeg-programs.mjs";
import scan from "./planted/jpeg-scan.mjs";
import squares from "./planted/jpeg-squares.mjs";
import png, { programs as pngPrograms } from "./planted/png.mjs";
import { some } from "./planted/reasons.mjs";
import requests from "./planted/requests.mjs";
import tiff from "./planted/tiff.mjs";
import vp8Compiled from "./planted/vp8-compiled.mjs";
import drawing from "./planted/vp8-drawing.mjs";
import levels from "./planted/vp8-levels.mjs";
import modes from "./planted/vp8-modes.mjs";
import vp8Programs from "./planted/vp8-programs.mjs";
import pixels from "./planted/vp8l-pixels.mjs";
import writers from "./planted/writers.mjs";

const native = resolve(import.meta.dirname, "../.."), build = resolve(process.env.BUILD_DIR ?? join(native, "../build/native"));
const { values: { lean, compiled, places, shard, jobs, also }, positionals: words } = parseArgs({ allowPositionals: true, options: {
    lean: { type: "boolean" }, compiled: { type: "boolean" }, places: { type: "boolean" }, shard: { type: "string", default: "1/1" }, jobs: { type: "string", default: String(availableParallelism()) },
    also: { type: "string", multiple: true, default: [] },
} });
const inCode = [...writers, ...deflate, ...bmp, ...gif, ...frames, ...png, ...modes, ...levels, ...drawing, ...scan, ...lanes, ...squares, ...pixels, ...tiff, ...requests], programs = [...vp8Programs, ...jpegPrograms, ...pngPrograms, ...gifPrograms, ...framePrograms], known = join(build, "planted");
// Those for prove.sh
const inCompiled = [...vp8Compiled, ...compiledOnes];
// How many GB there are for all proofs together, as in prove.mjs
const room = Math.max(1, Math.floor(Math.min(totalmem(), process.constrainedMemory() || Infinity) / 2 ** 30) - 2);

/** The function with a promise that this place is in, if there is one. Its name begins a line. A macro can make it, like name##_enter(). */
function functionAt(source, at) {
    const begin = [...source.matchAll(/^(?:#\s*define \w+|(?:name##)?([a-z_]\w*)\()/gm)].findLast(({ index }) => index <= at);
    const inside = begin?.[1] && source.indexOf("\n}", begin.index) >= at, head = inside && source.slice(begin.index, source.indexOf("\n{", begin.index));
    return inside && /^PROMISE\(/m.test(head) ? begin[1] : undefined;
}

/** Whether a proof uses the code of this function, and not only its promise. The comment in front of the proven one says so. */
function inlines(folder, name, inside) {
    const text = globSync("*.[ch]", { cwd: folder }).map(file => readFileSync(join(folder, file), "utf8")).find(text => new RegExp(`^${name}\\(`, "m").test(text)) ?? "";
    const at = text.search(new RegExp(`^${name}\\(`, "m"));
    return new RegExp(`\\binline [^;*]*\\b${inside}\\b`).test(text.slice(text.lastIndexOf("/*", at), at));
}

/** The code of a file with a mistake: what is wrong, the file, the function (or the module of Lean, or the proof of the compiled code), and the code before and after. The place has to be
 *  there once, and the proof of this function has to depend on it. Otherwise the code has moved, and the list has to follow. */
function planted(native, [what, file, name, from, to]) {
    const path = join(native, file), source = readFileSync(path, "utf8"), at = source.indexOf(from), inside = functionAt(source, at);
    if (at < 0 || source.includes(from, at + 1)) throw new Error(`${what}: ${file} has to have this once: ${from}`);
    if (inside && !inCompiled.some(mistake => mistake[2] === name) && !name.startsWith("Spec.") && !name.endsWith(inside) && !inlines(dirname(path), name, inside)) throw new Error(`${what}: this is in ${inside}(), and not in ${name}(): ${from}`);
    return source.slice(0, at) + to + source.slice(at + from.length);
}

const run = (command, args, options) => new Promise(done => execFile(command, args, { ...options, maxBuffer: 2 ** 26 }, (error, out, errors) => done({ good: !error, text: out + errors || String(error) })));

/** Whether prove.mjs accepts all of these functions, and otherwise why it refuses the first one. A program that doesn't compile, a crash, and too
 *  little time or memory say nothing about its promise. */
async function proofs(folder, names, [, , , , , reason = some] = [], ...options) {
    const { good, text } = await run("node", [join(folder, "native/proofs/memory/prove.mjs"), "--lines", "8", ...options, ...names], { env: { ...process.env, BUILD_DIR: build, GITHUB_ACTIONS: "" } });
    const refusals = [...text.matchAll(new RegExp(`^FAILED ${names[0]} .*\\n((?:    .*\\n)*)`, "gm"))].map(([, lines]) => lines);
    return { accepted: good, reasons: refusals.find(lines => lines.includes("--trace ") && (typeof reason === "string" ? lines.includes(reason) : reason.test(lines))), text, again: text.includes("(as before)\n    ") };
}

/** The texts of a module of Lean and of all those that it imports. Those of Lean itself have no file here. */
function textsOf(folder, name, texts = new Map()) {
    const file = join(folder, `${name.replaceAll(".", "/")}.lean`);
    if (texts.has(name) || !existsSync(file)) return texts;
    texts.set(name, readFileSync(file, "utf8"));
    for (const [, other] of texts.get(name).matchAll(/^(?:\w+ )*import (?:all )?(\S+)/gm)) textsOf(folder, other, texts);
    return texts;
}

/** The same with Lean. The mistake has to be in this proof, and not in the translation. */
async function definitions(folder, names, mistake) {
    const cwd = join(folder, "native/proofs"), modules = names.flatMap(name => [...textsOf(cwd, name).keys()]);
    // CBMC takes some seconds to read the C code of each program, so this leaves out those that no proof here is about.
    const followed = [...new Set(modules.filter(name => /^Spec\.\w+Followed$/.test(name)).map(name => name.slice(5)))];
    if (!followed.length) return { text: `No program is a part of ${names.join(", ")}.` };
    const written = await run("node", [join(cwd, "memory/lean.mjs"), "--write", ...followed]);
    if (!written.good) return { text: written.text };
    const all = [names, ...["lean-toolchain", "lakefile.toml"].map(file => readFileSync(join(cwd, file), "utf8")), ...names.flatMap(name => [...textsOf(cwd, name)])];
    const before = join(known, createHash("sha256").update(JSON.stringify(all)).digest("hex"));
    if (mistake && existsSync(before)) return { reasons: readFileSync(before, "utf8"), again: true };
    // What Lean has proven already stays valid in the copy.
    if (existsSync(join(build, "lake"))) cpSync(join(build, "lake"), join(folder, "build/native/lake"), { recursive: true, preserveTimestamps: true });
    const { good, text } = await run("lake", ["build", ...names], { cwd }), errors = text.split("\n").filter(line => line.startsWith("error: Spec/"));
    const reasons = errors.length && errors.every(line => line.startsWith(`error: ${names[0].replace(".", "/")}.lean`)) ? errors.slice(0, 3).join("\n") : undefined;
    if (mistake && reasons) writeFileSync(before, reasons);
    return { accepted: good, reasons, text };
}

/** The same with z3 and the compiled code. The mistake has to give a wrong result, and may not only stop the compiler. */
async function results(folder, names, [, , , , , reason] = []) {
    // The faults that our tools have to find first are the same in each copy.
    const proven = join(folder, "build/native/proven");
    if (existsSync(join(build, "proven"))) cpSync(join(build, "proven"), proven, { recursive: true });
    const { good, text } = await run("bash", [join(folder, "native/test/prove.sh"), ...names], { env: { ...process.env, BUILD_DIR: join(folder, "build/native"), KERNELS: "" } });
    const reasons = text.split("\n").filter(line => names.some(name => line.startsWith(name) && "(:".includes(line[name.length])) && line.includes(reason)).slice(0, 3).map(line => line.slice(0, 300)).join("\n");
    return { accepted: good, reasons: good ? undefined : reasons || undefined, text };
}

/** Is the check right about a copy of the sources, maybe with a mistake? Without `last`, undefined means that it needs more time or memory. */
async function check(names, mistake, last, ...options) {
    const folder = mkdtempSync(join(build, "planted-")), begin = Date.now();
    try {
        cpSync(native, join(folder, "native"), { recursive: true, filter: file => !["node_modules", ".lake"].includes(basename(file)) });
        if (mistake) writeFileSync(join(folder, "native", mistake[1]), planted(native, mistake));
        const { accepted, reasons, text, again } = lean ? await definitions(folder, names, mistake) : compiled ? await results(folder, names, mistake) : await proofs(folder, names, mistake, ...mistake ? ["--results", known] : [], ...options);
        const right = mistake ? Boolean(reasons) : accepted, answer = mistake ? "refused" : "accepted", time = mistake && again ? "as before" : `${Math.round((Date.now() - begin) / 1000)} s`;
        const about = `${mistake?.[0] ?? "no mistake"} (${names.join(", ")}, ${time})`;
        if (!right && !accepted && !last) return undefined;
        console.log(right ? `${answer}: ${about}${reasons ? `\n${reasons.trimEnd()}` : ""}` : `NOT ${answer.toUpperCase()}: ${about}\n${text.slice(-3000).trimEnd()}`);
        return right;
    } finally {
        rmSync(folder, { recursive: true, force: true });
    }
}

if (places) {
    for (const mistake of [...inCode, ...programs, ...inCompiled]) planted(native, mistake);
    console.log(`All ${inCode.length + programs.length + inCompiled.length} mistakes have their place.`);
    process.exit(0);
}
const [part, parts] = shard.split("/").map(Number);
const chosen = (lean ? programs : compiled ? inCompiled : inCode).filter(mistake => !words.length || words.some(word => mistake.slice(0, 3).some(text => text.includes(word)))).filter((_, i) => i % parts === part - 1);
if (!chosen.length) throw new Error("There is no such mistake.");
mkdirSync(known, { recursive: true });
if (!await check([...new Set(chosen.map(([, , name]) => name))], undefined, true, "--jobs", jobs, ...also.flatMap(folder => ["--also", resolve(folder)]))) process.exit(1);

// Several at the same time, each one with the same share of the memory. Those that need more run again with half as many, and so on. Lean takes about 4 GB.
// The proofs of the compiled code use all CPUs by themselves.
let refused = 0;
for (let rest = chosen, count = lean ? Math.max(1, Math.min(jobs, Math.floor(room / 4))) : compiled ? 1 : Number(jobs); rest.length; count = Math.ceil(count / 2)) {
    const waiting = [...rest], again = [], share = String(Math.floor(room / count));
    await Promise.all(Array.from({ length: count }, async () => {
        for (let mistake; mistake = waiting.shift();) {
            const right = await check([mistake[2]], mistake, count === 1, "--jobs", "1", "--memory", share);
            if (right === undefined) again.push(mistake);
            else refused += right;
        }
    }));
    rest = again;
}
console.log(`${refused} of ${chosen.length} mistakes are refused`);
process.exitCode = refused === chosen.length ? 0 : 1;
