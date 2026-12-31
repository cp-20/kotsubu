// Would the proofs notice a mistake? The lists in planted/ have some for the code, and for the programs that say what is right (vp8.h, vp8-modes.h,
// vp8-header.h, vp8l-steps.h, jpeg-scan.h and jpeg-waves.h). Each one is planted in a copy of the sources of its own. There, prove.mjs has to refuse the
// function because a promise isn't kept, and for a program, Lean has to refuse that it is the one of the definition. Some are for prove.sh, which looks at the compiled code.
// That only means something if the same check accepts everything without a mistake. So each run begins with that. Results of earlier proofs of exactly
// the same program count there, like for prove.mjs, also those in other folders with --also. In the same way, a mistake that was refused before doesn't
// run again. These results are in build/native/planted/.
//     node native/proofs/memory/planted.mjs [--lean | --compiled] [--shard 1/4] [--jobs N] [--also FOLDER] [WORDS...]
//     node native/proofs/memory/planted.mjs --places
// --lean takes the mistakes in the programs, which need Lean, --compiled those for prove.sh, which needs Emscripten, and otherwise it takes all the others. With --compiled --random, random
// numbers have to notice them, without any proof. WORDS chooses those that have one of them in
// their description, file or function. For the compiled code, the list also says which input of a proof has to refuse the mistake, and only that one runs. --places only looks whether each mistake still has its place in the code, which takes no time.
import { execFile } from "node:child_process";
import { createHash } from "node:crypto";
import { cpSync, existsSync, globSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism, totalmem } from "node:os";
import { basename, dirname, join, resolve } from "node:path";
import { parseArgs } from "node:util";
import avif from "./planted/avif.mjs";
import bmp from "./planted/bmp.mjs";
import colorGrid from "./planted/color-grid.mjs";
import compiledOnes from "./planted/compiled.mjs";
import deflate from "./planted/deflate.mjs";
import frames, { programs as framePrograms } from "./planted/frames.mjs";
import gif, { programs as gifPrograms } from "./planted/gif.mjs";
import lanes from "./planted/jpeg-lanes.mjs";
import order from "./planted/jpeg-order.mjs";
import jpegPrograms from "./planted/jpeg-programs.mjs";
import jpegWritten from "./planted/jpeg-written.mjs";
import scan from "./planted/jpeg-scan.mjs";
import scans from "./planted/jpeg-scans.mjs";
import squares from "./planted/jpeg-squares.mjs";
import tables, { programs as tablePrograms } from "./planted/jpeg-tables.mjs";
import png, { programs as pngPrograms } from "./planted/png.mjs";
import profile, { programs as profilePrograms } from "./planted/profile.mjs";
import { leanRefusal, some } from "./planted/reasons.mjs";
import repeats, { programs as stripPrograms } from "./planted/repeats.mjs";
import requests from "./planted/requests.mjs";
import svg from "./planted/svg.mjs";
import tiff, { programs as tiffPrograms } from "./planted/tiff.mjs";
import vp8Compiled from "./planted/vp8-compiled.mjs";
import drawing from "./planted/vp8-drawing.mjs";
import levels from "./planted/vp8-levels.mjs";
import modes from "./planted/vp8-modes.mjs";
import movie from "./planted/movie.mjs";
import pieces from "./planted/pieces.mjs";
import vp8Programs from "./planted/vp8-programs.mjs";
import pixels from "./planted/vp8l-pixels.mjs";
import vp8lPrograms from "./planted/vp8l-programs.mjs";
import webpReaders from "./planted/webp-readers.mjs";
import writers, { programs as writerPrograms } from "./planted/writers.mjs";

const native = resolve(import.meta.dirname, "../.."), build = resolve(process.env.BUILD_DIR ?? join(native, "../build/native"));
const { values: { lean, compiled, random, places, shard, jobs, also }, positionals: words } = parseArgs({ allowPositionals: true, options: {
    lean: { type: "boolean" }, compiled: { type: "boolean" }, random: { type: "boolean" }, places: { type: "boolean" }, shard: { type: "string", default: "1/1" }, jobs: { type: "string", default: String(availableParallelism()) },
    also: { type: "string", multiple: true, default: [] },
} });
const handwritten = [...jpegWritten, ...writerPrograms];
const inCode = [...avif, ...writers, ...movie, ...deflate, ...bmp, ...gif, ...frames, ...png, ...profile, ...modes, ...levels, ...drawing, ...scan, ...scans, ...lanes, ...squares, ...order, ...tables, ...colorGrid, ...pixels, ...webpReaders, ...svg, ...tiff, ...requests, ...repeats], programs = [...profilePrograms, ...tiffPrograms, ...stripPrograms, ...vp8Programs, ...vp8lPrograms, ...jpegPrograms, ...handwritten, ...tablePrograms, ...pngPrograms, ...gifPrograms, ...framePrograms, ...pieces], known = join(build, "planted");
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

/** Whether prove.mjs accepts all of these functions. For a mistake, it only looks for a failure like the one in the list, which is much faster than to prove
 *  all the rest. If there is none, this looks for others, to say whether the list is old or the proof has become weaker. A program that doesn't compile, a
 *  crash, and too little time or memory say nothing about a promise. */
async function proofs(folder, names, mistake, ...options) {
    if (!mistake) return kept(folder, names, some, ...options);
    const [name] = names, reason = mistake[5] ?? some, pattern = typeof reason === "string" ? reason.replace(/[.*+?^${}()|[\]\\]/g, "\\$&") : reason.source;
    const { accepted, reasons, text, again } = await kept(folder, names, reason, "--expect", pattern, ...options);
    if (reasons || !accepted) return { accepted, reasons, text, again };
    const all = await kept(folder, names, some, ...options);
    return { accepted, text: `${text}\n${all.reasons ? `The list is old: ${name}() refuses this mistake for another reason now:\n${all.reasons}` :
        all.accepted ? `The proof has become weaker: ${name}() accepts this mistake.` : `Nobody knows whether ${name}() refuses this mistake for another reason:\n${all.text}`}` };
}

/** What prove.mjs says with these options, and why it refuses the first function */
async function kept(folder, names, reason, ...options) {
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

// The successful check without a mistake leaves an immutable copy of
// its sources. A change to a Lean theorem in that copy has exactly the
// same C input. A change to a C file still needs a fresh translation.
let checked;
const generated = new Set();

/** The same with Lean. The mistake has to be in this proof, and not in the translation. */
async function definitions(folder, names, mistake, sameInput) {
    const cwd = join(folder, "native/proofs");
    // Claims.lean belongs to check.sh. Only a failed proof in Pieces.lean counts.
    // A failure to read the changed definition or to build the allocator does not.
    if (names.includes("Pieces")) {
        const files = ["lean-toolchain", "check.sh"].map(file => readFileSync(join(cwd, file), "utf8"));
        const before = join(known, createHash("sha256").update(JSON.stringify([...files, ...textsOf(cwd, "All")])).digest("hex"));
        if (mistake && existsSync(before)) return { reasons: readFileSync(before, "utf8"), again: true };
        const { good, text } = await run("bash", ["check.sh", "proofs"], { cwd, env: { ...process.env, BUILD_DIR: join(folder, "build/native"), JOBS: "1" } });
        const errors = text.split("\n").filter(line => /error(?:\([^)]+\))?:/.test(line));
        const reasons = !good && errors.length && errors.every(line => /^Pieces\.lean:\d+:\d+: error: omega could not prove/.test(line)) ? errors.slice(0, 3).join("\n") : undefined;
        if (mistake && reasons) writeFileSync(before, reasons);
        names = names.filter(name => name !== "Pieces");
        if (!good || !names.length) return { accepted: good, reasons, text };
    }
    const modules = names.flatMap(name => [...textsOf(cwd, name).keys()]);
    // CBMC takes some seconds to read the C code of each program, so this leaves out those that no proof here is about.
    const followed = [...new Set(modules.filter(name => /^Spec\.\w+Followed$/.test(name)).map(name => name.slice(5)))];
    const inputOf = name => "proofs/" + name.replaceAll(".", "/") + ".lean";
    if (followed.length) {
        if (!sameInput || followed.some(name => !generated.has(name))) {
            const written = await run("node", [join(cwd, "memory/lean.mjs"), "--write", ...followed]);
            if (!written.good) return { text: written.text };
            if (!mistake) for (const name of followed) generated.add(name);
        }
    } else if (names.some(name => !programs.some(([, source, proof]) => proof === name && source === inputOf(name)))) {
        return { text: `No program is a part of ${names.join(", ")}.` };
    }
    // For a mistake in a Lean definition, check that the theorem uses that file.
    if (mistake && mistake[1].endsWith(".lean") && !modules.some(name => inputOf(name) === mistake[1]))
        return { text: `${mistake[1]} is not an input of ${names.join(", ")}.` };
    if (mistake && !mistake[1].endsWith(".lean") && !followed.length)
        return { text: `No program uses ${mistake[1]} in ${names.join(", ")}.` };
    const all = [names, ...["lean-toolchain", "lakefile.toml"].map(file => readFileSync(join(cwd, file), "utf8")), ...names.flatMap(name => [...textsOf(cwd, name)])];
    const before = join(known, createHash("sha256").update(JSON.stringify(all)).digest("hex"));
    if (mistake && existsSync(before)) {
        const reasons = leanRefusal(names[0], readFileSync(before, "utf8"));
        if (reasons) return { reasons, again: true };
    }
    // What Lean has proven already stays valid in the copy.
    if (existsSync(join(build, "lake"))) cpSync(join(build, "lake"), join(folder, "build/native/lake"), { recursive: true, preserveTimestamps: true });
    const { good, text } = await run("lake", ["build", ...names], { cwd });
    const reasons = good ? undefined : leanRefusal(names[0], text);
    if (mistake && reasons) writeFileSync(before, reasons);
    return { accepted: good, reasons, text };
}

/** The same with z3 and the compiled code. The mistake has to give a wrong result, and may not only stop the compiler. Only the input in the list has
 *  to refuse it. If that doesn't, this looks for another one, to say whether the list is old or the proof has become weaker. */
async function results(folder, inputs, mistake) {
    const { accepted, reasons, text } = await proven(folder, inputs, mistake);
    if (!mistake || reasons || !accepted) return { accepted, reasons, text };
    const [, , name, , , reason] = mistake, all = await proven(folder, [name], mistake, { UNTIL_REFUSED: reason });
    return { accepted, text: `${text}\n${all.reasons ? `The list is old: ${inputs} accepts this mistake now, but another input refuses it:\n${all.reasons}` :
        all.accepted ? `The proof has become weaker: no input of ${name} refuses this mistake.` : `No input of ${name} says "${reason}":\n${all.text}`}` };
}

/** A compiled proof with no arguments can still have several numbered parts. */
function aboutInput(name, line) {
    if (!line.startsWith(name)) return false;
    const suffix = line.slice(name.length);
    return suffix.startsWith(":") || suffix.startsWith("(") || /^ part [1-9]\d* of [1-9]\d*:/.test(suffix);
}

/** What prove.sh says about these functions or inputs. What it remembers about the right version also helps with each mistake, above all that
 *  our tools refuse what is wrong. */
async function proven(folder, names, mistake, env = {}) {
    const own = join(folder, "build/native"), before = join(build, "proven"), [, , name, , , reason] = mistake ?? [];
    if (mistake && existsSync(before)) cpSync(before, join(own, "proven"), { recursive: true });
    const { good, text } = await run("bash", [join(folder, "native/test/prove.sh"), ...random ? ["random"] : [], ...names], { env: { ...process.env, BUILD_DIR: mistake ? own : build, KERNELS: "", ...env } });
    const reasons = mistake && text.split("\n").filter(line => aboutInput(name, line) && (random ? !line.includes("it took more than") : line.includes(reason))).slice(0, 3).map(line => line.slice(0, 300)).join("\n");
    return { accepted: good, reasons: good ? undefined : reasons || undefined, text };
}

/** Is the check right about a copy of the sources, maybe with a mistake? Without `last`, undefined means that it needs more time or memory. */
async function check(names, mistake, last, ...options) {
    const folder = mkdtempSync(join(build, "planted-")), begin = Date.now();
    try {
        const sameInput = lean && checked && mistake?.[1].endsWith(".lean") && !names.includes("Pieces") && !mistake[1].endsWith("Followed.lean");
        const source = sameInput ? join(checked, "native") : native;
        cpSync(source, join(folder, "native"), { recursive: true, filter: file => !["node_modules", ".lake"].includes(basename(file)) });
        if (mistake) writeFileSync(join(folder, "native", mistake[1]), planted(source, mistake));
        const { accepted, reasons, text, again } = lean ? await definitions(folder, names, mistake, sameInput) : compiled ? await results(folder, names, mistake) : await proofs(folder, names, mistake, ...mistake ? ["--results", known] : [], ...options);
        const right = mistake ? Boolean(reasons) : accepted, answer = mistake ? "refused" : "accepted", time = mistake && again ? "as before" : `${Math.round((Date.now() - begin) / 1000)} s`;
        const about = `${mistake?.[0] ?? "no mistake"} (${names.join(", ")}, ${time})`;
        if (!right && !accepted && !last) return undefined;
        console.log(right ? `${answer}: ${about}${reasons ? `\n${reasons.trimEnd()}` : ""}` : `NOT ${answer.toUpperCase()}: ${about}\n${text.slice(-3000).trimEnd()}`);
        if (lean && !mistake && right && generated.size) {
            checked = folder;
            process.once("exit", () => rmSync(folder, { recursive: true, force: true }));
        }
        return right;
    } finally {
        if (folder !== checked) rmSync(folder, { recursive: true, force: true });
    }
}

if (places) {
    const lost = [...inCode, ...programs, ...inCompiled].flatMap(mistake => { try { return planted(native, mistake) && []; } catch (error) { return [error.message]; } });
    if (lost.length) throw new Error(`${lost.length} mistakes have lost their place:\n${lost.join("\n")}`);
    // formulas.mjs needs the package z3-solver, which isn't in every checkout.
    const titles = await import("../../test/formulas.mjs").then(({ PROOFS }) => new Set(PROOFS.map(({ title }) => title)), error => { if (!/MODULE_NOT_FOUND/.test(error.code) || !error.message.includes("z3-solver")) throw error; });
    if (!titles) console.log("z3-solver isn't installed, so nobody has looked whether the inputs for compiled code exist.");
    for (const [what, , name, , , , input] of inCompiled) {
        if (!input || !aboutInput(name, `${input}:`)) throw new Error(`${what}: the list has to say which input of ${name} refuses this`);
        if (titles && !titles.has(input)) throw new Error(`${what}: formulas.mjs has no proof ${input}`);
    }
    console.log(`All ${inCode.length + programs.length + inCompiled.length} mistakes have their place.`);
    process.exit(0);
}
const [part, parts] = shard.split("/").map(Number);
// The proof that has to refuse a mistake, or for compiled code only one of its inputs
const proofOf = mistake => compiled ? mistake[6] : mistake[2];
const chosen = (lean ? programs : compiled ? inCompiled : inCode).filter(mistake => !words.length || words.some(word => mistake.slice(0, 3).some(text => text.includes(word)))).filter((_, i) => i % parts === part - 1);
if (!chosen.length) throw new Error("There is no such mistake.");
mkdirSync(known, { recursive: true });
if (!await check([...new Set(chosen.map(proofOf))], undefined, true, "--jobs", jobs, ...also.flatMap(folder => ["--also", resolve(folder)]))) process.exit(1);

// Several at the same time, each one with the same share of the memory. Those that need more run again with half as many, and so on. Lean takes about 4 GB.
// A single input of a proof of the compiled code needs one CPU, and up to 3 GB.
let refused = 0;
for (let rest = chosen, count = lean ? Math.max(1, Math.min(jobs, Math.floor(room / 4))) : compiled ? Math.max(1, Math.min(jobs, Math.floor(room / 3))) : Number(jobs); rest.length; count = Math.ceil(count / 2)) {
    const waiting = [...rest], again = [], share = String(Math.floor(room / count));
    await Promise.all(Array.from({ length: count }, async () => {
        for (let mistake; mistake = waiting.shift();) {
            const right = await check([proofOf(mistake)], mistake, count === 1, "--jobs", "1", "--memory", share);
            if (right === undefined) again.push(mistake);
            else refused += right;
        }
    }));
    rest = again;
}
console.log(`${refused} of ${chosen.length} mistakes are refused`);
process.exitCode = refused === chosen.length ? 0 : 1;
