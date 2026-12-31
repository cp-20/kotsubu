// Prove with CBMC that functions keep their promises about memory.
//
//   prove.mjs [NAME...]         all functions with a PROMISE, or only these. Several files can
//                               have one with the same name.
//   prove.mjs --file FILE       those of this file, e.g. svg/path.c (can be repeated)
//   prove.mjs --shard 2/4       the second of four parts that take about the same time, for
//                               several computers. If they all have the same --also, only the
//                               time of what isn't proven there counts.
//   prove.mjs --slow            after a complete run: write slow.txt, which knows these times
//   prove.mjs --missing         look for macros that get two meanings with the options of any proof,
//                               check that the proofs in slow.txt still exist and compare the functions
//                               that no proof reaches with unproven.txt. --write updates the list
//                               and drops obsolete times. "only compiled" are those that the
//                               proofs don't read, because of #if. A function without a PROMISE that a proof
//                               reaches is a part of that proof. With NAME..., it tells which ones
//                               these are.
//   prove.mjs --trace PROPERTY NAME
//                               how it can fail, e.g. --trace read_row.pointer_dereference.3 read_row
//
// --jobs N at the same time, --limit SECONDS (1800) and --memory GB for each proof (all that the
// computer has, except for 2 GB), --patience SECONDS (60) until z3 gets a question in another way (a
// single check has eight times as long), --again for what is proven already, --lines N (30) of what is
// wrong. --also FOLDER (can be
// repeated) takes over what is proven in the build/native/memory of another checkout, if it is still
// the same. planted.mjs uses --results FOLDER, which gets all new results, even of what is wrong, so
// that they don't replace those of the right code. It also uses --expect PATTERN: only look at the checks whose
// failure has such a text, and stop at the first one that fails. To find a failure is much faster than to
// prove everything else, but if there is none, this says nothing about the other checks.
//
// Each result comes with the seconds that it took, and with the memory if that was 1 GB or more. If
// a proof needs almost as much as CI has, chance decides there. The same is true for more than half of
// the time that one has, because the solvers can take several times as long the next time. So the last
// lines name those, also if they were proven before.
//
// Each function gets any arguments which it accepts according to its PROMISE in the source, and
// static variables have any value. The proof covers every read and write of the code, integer
// overflows, and that its loops end. Calls of functions with a PROMISE count as if they did
// anything which that allows. Functions without one are part of the proofs of their callers. So
// the promises are the only thing that the proofs share. The compiler gets nothing else of the
// file than what a proof needs (slice.mjs). As long as that stays the same, it isn't repeated.
//
// A promise that nothing can satisfy would make everything true. So the end of each function also
// has to be within reach. A function that always fails would keep "!returned || ..." as well. So if
// gives() begins with a condition about the returned value, both sides of it have to be within
// reach, except for a side that no value at all is on, for example because of "cases". faults.c has
// faults that have to be found first.
//
// Loops need LOOP. CBMC unwinds loops with a constant number of passes by itself, but only if no
// other loop in the same proof has LOOP. The option "unwind" is for the other ones.
//
// A comment right before a function, or before its PROMISE in a header, can have further options:
// "Proof: inline f g; unwind f.0:9; object-bits 12; values".
// - "inline" takes the code of f instead of its promise.
// - Calculations with vectors give any result, except with "values", and loads do so with
//   "any-loads" (see wasm_simd128.h).
// - "bytewise" is for promises about what loads and stores of vectors copy (see there, too).
// - "products" is for small facts about products (see lines.h), which z3 proves.
// - "floats" lets z3 substitute equal expressions before it proves the checks about IEEE floats.
//   CBMC uses its usual SAT solver to get examples, including one that reaches the end.
// - "z3" proves everything with z3, and each promise and keeps() on its own. That is much better for
//   what tables contain, and much slower for most other functions.
// - "no-tables" is for functions that don't look into large tables, although they mention numbers from anything(), and for
//   those with an array of structures in an array, such as codes[k].limit[n], where CBMC stops with "unexpected array
//   expression" otherwise. "tables" is for the opposite: functions that read from a large array without such numbers.
// - "flat-tables" turns tables into single bits for the solver. That takes a lot of memory, but not the changes of large
//   parts of a table, which are slow otherwise.
// - "choose" is for functions that look something up in a large table (see contracts.h).
// - "known-bytes" is for facts about the bits of a file, which can be anything elsewhere (see jpeg-squares.h).
// - "any-tables" is for functions that only pass on that the tables for codes are right (see jpeg-codes.h), and change none of them.
// - "closed-tables" hides what the tables of zlib-reader.c contain: promises only have the names of such facts (see
//   zlib-codes.h). "closed-input" hides the bytes that it reads (see zlib-says.h).
// - "any-tails" is the same for functions that only read the tables for fewer bits (see lane-tables.h).
// - "open-steps" is for functions whose promises say what the tables of the JPEG lanes contain (see lane-tables.h).
// - "own-tables" is for functions that fill all of the memory which they get for a table (see jpeg-steps.h).
// - "cases X" makes two proofs, with the macro X as 1 and as 0, "cases X:3" also one with 2, and
//   "cases X Y" one for each combination. That is much faster if promises tell kinds of data
//   apart. X stands for a condition that doesn't change during the function, and all parts of
//   these promises have to say themselves which kind they are for.
// - "batch 32" asks CBMC about at most 32 ordinary checks at once within each part, for large tables. It does not
//   change which checks belong to the part. Those about reaching the end still go together.
//   If a batch needs too much memory, CBMC tries the same checks in smaller batches.
// - "separate" gives CBMC each condition of a promise on its own: "x || (a && b)" as "x || a" and
//   "x || b". That is much faster for some functions with many conditions, and slower for others.
// - "parts 3" makes three proofs, each for a third of the checks. That is for functions that take
//   several minutes, if no small part of them is to blame.
// - "no-tables" is for functions that mention anything(), but have no large table. They can need a
//   small part of the time and memory then. The proof also goes on like this if CBMC stops with that
//   message or takes too much memory. So for those, this option only saves time.
// - "conversions" also proves that numbers fit where the function converts them to integers. In
//   svg/, only functions with this option may convert numbers with a fractional part.
// - "trusted" takes the promise without a proof. It is for tiny functions with a fact that CBMC
//   can't express, such as that all pointers in a list are valid, and as long as nobody has proven
//   a promise that others need. --missing names them, and it also lists what only they contain.
//   With a name like open_x, it tells what the last call has left behind in a structure that
//   nobody else changes. That is true because each function with open_x() has to end with
//   check_x(), which needs the same, or has to free the structure.
//
// A file that defines X_SAYS has a second program next to the code, which says what the results have
// to be. There, promises have more in X_MEANS(...), and these functions are proven a second time. In
// front of them, "Meaning: ..." has the options for that. Two files can know different X_MEANS(). "formula NAME..." is for functions with
// vectors or products: test/formulas.mjs proves what they promise in X_MEANS(), and the usual proof
// is about the rest. --missing names them.
//
// A proof can compare a function with a small program, whose variables stand in a header of this folder,
// like lzw.h. The promises only speak about the last values of these variables. So they have to come
// from the steps of the program: no function of another file may write them. bad_lzw_numbers() in
// faults.c does. The option "meddles" allows it there, for faults that a promise has to refuse.
//
// Some promises in headers need more in their own file, with a macro that only this one defines.
// Its functions keep it true for a structure from one call to the next, but nobody proves it in
// other files. --missing names these promises as "hidden". What other files see of gives() has to
// follow from what this file proves. jpeg-reader.c has a proof of that, but for the others only
// people make sure of it.
import { spawn } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism, totalmem } from "node:os";
import { basename, dirname, join, relative, resolve } from "node:path";
import { parseArgs } from "node:util";
import { properties } from "./properties.mjs";
import { Source, mentioned, plain, separated, withoutResults } from "./slice.mjs";

const here = import.meta.dirname, native = resolve(here, "../.."), build = resolve(process.env.BUILD_DIR ?? join(native, "../build/native")), work = join(build, "memory");
const hidden = "only_with_open_steps", end = "the end is within reach", some = "some result is of this kind", list = join(here, "unproven.txt"), slow = join(here, "slow.txt"), faults = join(here, "faults.c"), slug = text => text.replace(/\W/g, "-"), inside = (file, folder) => file.startsWith(folder + "/");
const compile = ["goto-cc", "-DCBMC", "-DNDEBUG", "-std=gnu11", "-include", join(here, "wasm32.h"), ...[here, native,
    ...["avif/prefix/include", "font"].map(f => join(build, f))].flatMap(f => ["-I", f])];
// What has to be true about all code. goto-instrument adds this before the promises. What they read
// themselves isn't checked: if something isn't there, its value is unknown, so nobody can prove or
// learn anything from it. These checks would take most of the time.
const checks = ["--bounds-check", "--pointer-check", "--pointer-overflow-check", "--pointer-primitive-check"];
// It adds these behind the promises, so that they are also about their words. For CBMC, a shift by -1
// or a sum that is too large has a value. So a promise could say something else than it seems to. Only
// what stands in every() isn't checked. One proof of the same words is enough, see checks().
const calculations = ["signed-overflow", "div-by-zero", "undefined-shift"];
const withoutThem = text => `#pragma CPROVER check push\n${calculations.map(c => `#pragma CPROVER check disable "${c}"\n`).join("")}${text}#pragma CPROVER check pop\n`;
const solver = ["--no-standard-checks", "--malloc-may-fail", "--malloc-fail-null", "--unwinding-assertions", "--no-self-loops-to-assumptions", "--slice-formula"];

// CBMC calls this with "-smt2 FILE". Keep every declaration, assertion and request for a model.
// With the default tactic z3 turns two copies of a calculation into bits before seeing that they
// must be equal. solve-eqs replaces the variables with their values first.
const floats = `#!/bin/sh
set -eu
test "$#" = 2 && test "$1" = -smt2 || exit 2
sed -i 's/^(check-sat)$/(check-sat-using (then solve-eqs simplify smt))/' "$2"
exec z3 "$@"
`;

// The results of earlier runs count as long as the same program gets the same options, and groups() divides it in the same way. A higher number makes them
// worthless. That is necessary if this file has believed something wrong. The results for faults.c only count for exactly this prover, so that it finds the
// faults itself after each change.
const edition = 1, prover = ["prove.mjs", "slice.mjs", "properties.mjs"].map(f => readFileSync(join(here, f), "utf8"));

// Options without a value, which the code can see as ANY_LOADS and so on
const switches = ["values", "any-loads", "bytewise", "products", "choose", "known-bytes", "any-tables", "closed-tables", "closed-input", "any-tails", "own-tables", "open-steps"];
const known = ["inline", "unwind", "object-bits", "trusted", "cases", "parts", "batch", "separate", "conversions", "z3", "floats", "no-tables", "tables", "flat-tables", "formula", "meddles", ...switches];

// Several runs at the same time can share the folder with the results. Each one compiles all files into a folder
// of its own, and see alone().
mkdirSync(work, { recursive: true });
const compiled = mkdtempSync(join(work, "run-"));
// The programs that run now. Each one has a group of its own: CBMC starts z3, which has to end with it.
const running = new Set(), stop = child => { try { process.kill(-child.pid, "SIGKILL"); } catch { /* All of the group has ended. */ } };
process.on("exit", () => { running.forEach(stop); rmSync(compiled, { recursive: true, force: true }); });
for (const signal of ["SIGINT", "SIGTERM", "SIGHUP"]) process.on(signal, (_, number) => process.exit(128 + number));
// What the proofs assume about libraries. A file with the name of the unit has no part in its own proofs.
const libraries = [], units = [];
// For the place of a function: its promise as each file sees it that has the function, in all "cases". See checks().
const views = new Map();

const { values: options, positionals: names } = parseArgs({ allowPositionals: true, options: {
    file: { type: "string", multiple: true, default: [] }, shard: { type: "string", default: "1/1" }, missing: { type: "boolean" }, slow: { type: "boolean" }, write: { type: "boolean" }, trace: { type: "string" },
    again: { type: "boolean" }, also: { type: "string", multiple: true, default: [] }, jobs: { type: "string", default: String(availableParallelism()) }, limit: { type: "string", default: "1800" },
    memory: { type: "string" }, patience: { type: "string", default: "60" }, lines: { type: "string", default: "30" }, results: { type: "string" }, expect: { type: "string" },
} });

// The solver is 10% faster with large pages of memory.
const env = { ...process.env, GLIBC_TUNABLES: "glibc.malloc.hugetlb=1" };

// How many GB there are for all proofs together, and for each one at most. On GitHub's machines that is CI_MEMORY.
const room = Math.max(1, Math.floor(Math.min(totalmem(), process.constrainedMemory() || Infinity) / 2 ** 30) - 2), most = Number(options.memory ?? room), CI_MEMORY = 13;

class Stop extends Error {}

const versions = new Map();
/** The version of a program, since another one could have another result */
function version(program) {
    if (!versions.has(program)) versions.set(program, run([program, "--version"]).then(r => r.text.trim()));
    return versions.get(program);
}

/** The largest address space that a program has had so far, in GB, since prlimit limits that. Only Linux tells. */
function peakOf(pid) {
    try { return Number(readFileSync(`/proc/${pid}/status`, "utf8").match(/^VmPeak:\s+(\d+) kB$/m)?.[1] ?? 0) / 2 ** 20; } catch { return 0; }
}

/** Run a program: whether it ended well, everything it printed, and whether it took too long. `output` is without its messages about errors, and
 *  `peak` is how many GB it needed, if they are limited. `patience` is the limit for z3 alone, from the line on that CBMC prints before it starts z3. */
function run(command, { folder, limit, memory, patience = Infinity, names = false } = {}) {
    if (memory) command = ["prlimit", `--as=${Math.floor(memory * 2 ** 30)}`, ...command];
    return new Promise((done, fail) => {
        const child = spawn(command[0], command.slice(1), { cwd: folder, env, detached: true, stdio: ["ignore", "pipe", "pipe"] }), out = [], errors = [];
        let late = false, peak = 0;
        running.add(child);
        const look = memory && setInterval(() => { peak = Math.max(peak, peakOf(child.pid)); }, 500);
        const timers = [], within = seconds => timers.push(setTimeout(() => { late = true; stop(child); }, seconds * 1000));
        if (limit) within(limit);
        const listing = command.includes("--show-properties") && properties(d => out.push(d), names);
        child.stdout.on("data", d => {
            if (listing) listing.add(d);
            else out.push(d);
            if (patience < Infinity && d.includes("Running SMT2 ")) within(patience);
        });
        child.stderr.on("data", d => errors.push(d));
        child.on("error", fail);
        child.on("exit", () => stop(child));
        child.on("close", (code, signal) => {
            timers.forEach(clearTimeout);
            clearInterval(look);
            running.delete(child);
            if (listing) listing.finish();
            const output = Buffer.concat(out).toString(), text = output + Buffer.concat(errors);
            // The system can also stop a program that needs too much.
            done({ code: code ?? 1, late, large: !late && (signal === "SIGKILL" || /bad_alloc|out of memory|Solver ran out/i.test(text)), output, text, peak });
        });
    });
}

/** The symbols of a compiled file, without their values: these can be larger than the longest string. */
async function symbols(program) {
    const child = spawn("cbmc", ["--show-symbol-table", "--json-ui", program], { stdio: ["ignore", "pipe", "inherit"] }), kept = [], begin = '\n        "value": {', close = "\n        }";
    let rest = "", hidden = false;
    for await (const chunk of child.stdout.setEncoding("latin1")) {
        rest += chunk;
        for (;;) {
            const mark = hidden ? close : begin, at = rest.indexOf(mark), until = at < 0 ? Math.max(0, rest.length - mark.length) : at;
            if (!hidden) kept.push(rest.slice(0, until));
            rest = rest.slice(at < 0 ? until : at + mark.length);
            if (at < 0) break;
            if (!hidden) kept.push('\n        "value": null');
            hidden = !hidden;
        }
    }
    return JSON.parse(kept.join("") + rest).find(x => x.symbolTable).symbolTable;
}

/** Do the same with all items, a few at the same time. The results have the order of the items. */
async function pool(items, action, jobs = Number(options.jobs)) {
    const all = [...items], results = [];
    let next = 0;
    await Promise.all(Array.from({ length: Math.min(jobs, all.length) }, async () => {
        while (next < all.length) {
            const i = next++;
            results[i] = await action(all[i]);
        }
    }));
    return results;
}

/** The types of what a promise writes */
const written = promise => (promise.namedSub["#spec_assigns"]?.sub ?? []).map(t => t.sub[1])
    .flatMap(t => t.id === "conditional_target_group" ? t.sub[1].sub : [t]).map(t => t.namedSub.type);

/** The source of the function at this place, without its last line */
function sourceAt({ file, line }) {
    const lines = readFileSync(file, "utf8").split("\n").slice(line - 1);
    return lines.slice(0, lines.indexOf("}")).join("\n");
}

/** The promise at this place in a header, where no body follows */
function promiseAt({ file, line }) {
    const lines = readFileSync(file, "utf8").split("\n").slice(line - 1), end = lines.findIndex(l => l === ");" || l === "}");
    return lines[end] === ");" ? lines.slice(0, end).join("\n") : "";
}

/** Whether a function of this file belongs to the program in `path`. The code in this folder is only for faults.c. */
const ours = path => file => inside(resolve(file), native) && (dirname(path) === here || !inside(resolve(file), here));

/** A C file with everything that it includes: its functions, and which of them call which */
class Unit {
    functions = new Map(); promises = new Map(); about = new Map(); chosen = new Map(); calls = new Map(); pointers = new Set(); #meant = new Set(); #sources = new Map(); #options = new Map();
    constructor(path) { this.path = path; this.title = relative(native, path); this.says = /^#define \w+_SAYS$/m.test(readFileSync(path, "utf8")); }

    /** The words X_MEANS in which this file has more promises for a function than others, or nothing. A promise can also stand in a header. */
    means(name, place = this.functions.get(name)) {
        const promise = this.promises.get(name), text = this.says && place ? sourceAt(place) + (promise ? promiseAt(promise) : "") : "";
        return [...new Set([...text.matchAll(/\b\w+_MEANS(?=\()/g)].map(([word]) => word))].filter(word => this.#meant.has(word)).sort().join(" ");
    }

    /** The file as the compiler sees it with these macros. If a macro gets another meaning on the way, promises could say something else than they seem to.
     *  So -Werror refuses it, unless there is an #undef in between. */
    preprocessed(macros = []) {
        const key = macros.join(" ");
        if (!this.#sources.has(key)) this.#sources.set(key, this.#compiled([...compile, ...macros, "-E", "-Werror", this.path]).then(({ output }) => new Source(output)));
        return this.#sources.get(key);
    }

    /** The functions of the compiled program that aren't there for the proofs, with their files. That program has assembly where proofs read C code. */
    async unseen() {
        const assembly = join(compiled, `${slug(this.title)}-assembly.h`);
        writeFileSync(assembly, "#undef __has_feature\n#define __has_feature(x) 0\n");
        const { output } = await this.#compiled([...compile.filter(x => x !== "-DCBMC"), "-include", assembly, "-E", this.path]);
        // This #pragma changes no names.
        return [...new Source(output.replace(/^#pragma STDC FP_CONTRACT .*/gm, "")).used(ours(this.path)).functions].map(([name, file]) => `${name} (${relative(native, resolve(file))})`);
    }

    /** What is wrong with the file with these macros. Nothing of it is kept. */
    async clashes(macros) {
        const { code, text } = await run([...compile, ...macros, "-E", "-Werror", this.path, "-o", "/dev/null"]);
        return !code ? [] : errors(text).length ? errors(text) : [`${this.title}: ${text.slice(-500)}`];
    }

    async #compiled(command) {
        const result = await run(command), { code, text } = result;
        if (code) throw new Stop(`${this.title}: ${errors(text).slice(0, 5).join("\n") || text.slice(-500) || "it doesn't compile"}`);
        return result;
    }

    /** Learn what is in the file, if it has any function that this test wants */
    async read(wanted = () => true) {
        const source = await this.preprocessed(), { functions, promised, idle } = source.used(ours(this.path)), own = [...functions.keys()];
        if (idle.length) throw new Stop(`${this.title}: nobody calls ${idle.join(", ")}, so nothing proves the promise. Without "static", it gets a proof.`);
        // All functions of a file with a second program can be from other files.
        if (![...functions].some(([name, file]) => wanted(name, relative(native, resolve(file))) || wanted(name, this.title))) return this;
        // Files can follow different programs. Those that this one doesn't know are empty here.
        if (this.says) {
            // goto-cc doesn't list macros.
            for (const [, word] of (await this.#compiled(["gcc", ...compile.slice(1), "-E", "-dM", this.path])).output.matchAll(/^#define (\w+_MEANS)\([^)]*\) \S/gm)) this.#meant.add(word);
            if (!this.#meant.size) throw new Stop(`${this.title} has a second program, but no promises about it`);
        }
        const program = async (kind, text) => {
            const out = join(compiled, `${slug(this.title)}-${kind}.goto`);
            writeFileSync(`${out}.i`, text);
            await this.#compiled(["goto-cc", "-std=gnu11", "-c", `${out}.i`, "-o", out]);
            return out;
        };
        // A list of all symbols of the whole program could have a gigabyte.
        const table = await symbols(await program("outline", source.outline([...own, ...promised]))), code = await program("code", source.code(own));
        for (const [name, symbol] of Object.entries(table)) {
            if (symbol.type.id !== "code" || symbol.isType) continue;
            const file = symbol.location.file ? resolve(symbol.location.file) : "", line = Number(symbol.location.line ?? 0), place = { file, line, id: `${file}:${line}` };
            if (name.startsWith("contract::")) {
                const promised = name.slice(10), gives = new Set(source.promise(promised, "__CPROVER_ensures").split(/\W+/));
                this.promises.set(promised, place);
                const needs = source.promise(promised, "__CPROVER_requires"), looked = new Set([...needs.matchAll(/\bchosen_number\s*\+\s*(.*?)\s*>\s*0/gs)].flatMap(m => m[1].split(/\W+/)));
                const chosen = source.anything.filter(n => looked.has(n));
                this.chosen.set(promised, chosen);
                this.about.set(promised, chosen.filter(n => gives.has(n)));
                if (written(symbol.type).some(type => type.id === "pointer")) this.pointers.add(promised);
            } else if (functions.has(name)) {
                // A parameter x of f which hides a variable has the name f$$x there.
                this.functions.set(name, { ...place, type: symbol.prettyType.replaceAll(`${name}$$`, "") });
            }
        }
        if (dirname(this.title) === "svg") {
            const { text } = await run(["cbmc", "--no-standard-checks", "--conversion-check", "--show-properties", code]);
            for (const [, name] of text.matchAll(/function (\w+)\n.* on float to \w+ integer type conversion/g)) {
                if (this.functions.has(name) && !("conversions" in this.options(name)))
                    throw new Stop(`${this.title}: ${name}() converts a number to an integer. Use limited() or limited_between(), or the option "conversions".`);
            }
        }
        for (const [, caller, callee] of (await run(["goto-instrument", "--call-graph", code])).text.matchAll(/^(\w+) -> (\w+)$/gm))
            this.calls.set(caller, (this.calls.get(caller) ?? new Set()).add(callee));
        return this;
    }

    /** The promises that a proof uses, and the functions that it contains */
    reached(name, inline = []) {
        const used = new Set(), contained = new Set(), rest = [name];
        while (rest.length) {
            for (const callee of this.calls.get(rest.pop()) ?? []) {
                if (callee === name || this.promises.has(callee) && !inline.includes(callee)) used.add(callee);
                else if (!contained.has(callee)) {
                    contained.add(callee);
                    rest.push(callee);
                }
            }
        }
        return { used, contained };
    }

    /** What the promise of a function needs, as this file sees it */
    async needs(name) { return (await this.preprocessed()).promise(name, "__CPROVER_requires"); }

    /** Whether a proof of this function checks the calculations in the same promise, for all values that they can get. Then its callers don't have to do that
     *  again, which would take much longer. The macros of a file or of "cases" can give a promise other words. A function of a header is only proven in one of
     *  the files that have it, and in one of those with more promises for it. So all of them have to see the same ones. With some options, the proof of the
     *  function is about less than what others read: one entry of a table, or any property in place of the real one. */
    async checks(name, promise) {
        const place = async unit => {
            const found = (await unit.preprocessed()).functions.get(name);
            return found && `${resolve(found.file)} ${unit.means(name, found)}`;
        };
        const extra = this.options(name), less = ["trusted", "formula", "choose", "any-tables", "closed-tables", "closed-input"].some(x => x in extra), own = await place(this), key = `${own} ${name}`;
        if (!views.has(key)) views.set(key, Promise.all([...new Set([this, ...units])].map(async unit => {
            const other = await place(unit);
            if (!other || own && other !== own) return [];
            return [await Promise.all(kinds(extra.cases).map(async kind => (await unit.preprocessed(defined(kind))).promise(name)))];
        })));
        const seen = (await views.get(key)).flat();
        return !less && seen.length > 0 && seen.every(words => words.includes(promise));
    }

    source(name) { return sourceAt(this.functions.get(name)); }

    /** Whether this function, or one inside of its proof, changes a variable of a program in this folder. Only the functions there may do that. */
    async meddles(name) {
        if (this.path === faults && "meddles" in this.options(name)) return;
        const program = file => dirname(resolve(file)) === here && file.endsWith(".h"), source = await this.preprocessed(), variables = source.variables(program);
        for (const user of [name, ...this.reached(name).contained]) {
            const place = this.functions.get(user), found = place && !program(place.file) ? [...source.changes(user, variables)] : [];
            if (found.length) return `${user}() may not change ${found.join(", ")}, or take the address`;
        }
    }

    /** Each open_x() with a matching check_x() must end in that check, including when
     *  open_x() proves its own promise. The check needs the state that the step began with. */
    unchecked(name) {
        for (const user of [name, ...this.reached(name).contained]) {
            for (const open of [...this.calls.get(user) ?? []].filter(f => f.startsWith("open_") && this.promises.has(f))) {
                const check = open.replace("open", "check"), trusted = "trusted" in this.options(open);
                if (!trusted && !this.functions.has(check)) continue;
                const needed = this.functions.has(check) ? this.source(check) : "";
                const left = this.source(open).split("\n").map(l => trusted ? l.replace(/\bgives\b/, "needs") : l).filter(l => /\bneeds\b/.test(l) && !needed.includes(l));
                if (left.length) return `${check}() doesn't need all that ${open}() gives:\n${left.join("\n")}`;
                const [, given = "", rest = ""] = this.source(user).match(new RegExp(`\\n\\t${open}\\((.*)\\);\\n([^]*)`)) ?? [], body = "\n" + rest.replace(/\n\treturn [^()]*;$/, "");
                if (/\breturn\b/.test(body) || ![`\n\t${check}(${given});`, `\n\tfree(${given.split(", ").pop()});`].some(last => body.endsWith(last)))
                    return `${user}() has to end with ${check}(${given}), without a return in front of it`;
            }
        }
        return null;
    }

    /** The comment with "Proof:" or "Meaning:" before a function or its promise */
    options(name) {
        if (!this.#options.has(name)) this.#options.set(name, this.#read(name));
        return this.#options.get(name);
    }

    #read(name) {
        const found = {}, kind = this.means(name) ? "Meaning:" : "Proof:";
        for (const place of [this.functions.get(name), this.promises.get(name)]) {
            if (!place) continue;
            const lines = readFileSync(place.file, "utf8").split("\n").slice(0, place.line), last = lines.pop(), begin = lines.findLastIndex(l => !l.trim()) + 1;
            // In a header, the next function can follow without an empty line. The comment isn't for that one.
            const text = [...lines.slice(begin), last.slice(0, last.indexOf(name))].map(l => l.trim().replace(/^\*+/, "")).join(" ").match(/((?:Proof|Meaning):(?:(?!\*\/).)*)\*\/[^;}]*$/)?.[1];
            const own = text?.split(/(?=\b(?:Proof|Meaning):)/).find(t => t.startsWith(kind))?.slice(kind.length);
            for (const option of own?.split(";") ?? []) {
                const [key, ...values] = option.trim().split(/\s+/);
                if (!known.includes(key)) throw new Stop(`${name}: unknown option for the proof: ${key}`);
                const missing = key === "formula" && values.find(x => !readFileSync(join(native, "test/formulas.mjs"), "utf8").includes(`function* ${x}(`));
                if (missing) throw new Stop(`${name}: formulas.mjs has no ${missing}`);
                // Other files only see the comment next to the promise, and they have to know these, see checks().
                const promised = this.promises.get(name)?.file ?? place.file;
                if (["cases", "trusted"].includes(key) && place.file !== promised) throw new Stop(`${name}: "${key}" has to stand next to the promise in ${relative(native, promised)}, where other files see it`);
                if (key === "batch" && (values.length !== 1 || !Number.isSafeInteger(Number(values[0])) || Number(values[0]) < 1 ||
                    found.batch && found.batch[0] !== values[0])) throw new Stop(`${name}: batch needs one positive integer`);
                found[key] = [...new Set([...found[key] ?? [], ...values])];
            }
        }
        return found;
    }
}

/** Split "int (const char *text, int n)" into types and names */
function parameters(type) {
    const parts = [""];
    let depth = 0;
    for (const c of type.slice(type.indexOf("(") + 1, type.lastIndexOf(")"))) {
        if ("([{".includes(c)) depth++;
        if (")]}".includes(c)) depth--;
        if (c === "," && !depth) parts.push("");
        else parts[parts.length - 1] += c;
    }
    return parts.filter(p => !["", "void"].includes(p.trim())).map(p => p.replace(/\bconst\b/g, "").trim())
        .map(p => ({ text: p, name: (p.match(/\(\*\s*(\w+)\)/) ?? p.match(/(\w+)$/))[1] }));
}

/** CBMC can give an uninitialized union independent values for its bytes, halfwords and words.
 *  Any 16 bytes form a vector. Start with those bytes so that every view reads the same 128 bits. */
function argument({ text, name }) {
    if (!/^(?:vec|v128_t)\s+\w+$/.test(text)) return text;
    const input = `__vector_bytes_${name}`, bytes = Array.from({ length: 16 }, (_, i) => `${input}[${i}]`);
    return `unsigned char ${input}[16];\n\t${text} = { .b = { ${bytes.join(", ")} } }`;
}

/** Do this while no other run is in the folder. A run that was stopped can have left its number there. */
async function alone(folder, action) {
    const busy = join(folder, "busy"), lives = pid => { try { return process.kill(pid, 0); } catch { return false; } };
    mkdirSync(folder, { recursive: true });
    for (;;) {
        try {
            writeFileSync(busy, String(process.pid), { flag: "wx" });
            break;
        } catch (error) {
            if (error.code !== "EEXIST") throw error;
            const pid = existsSync(busy) ? Number(readFileSync(busy, "utf8")) : 0;
            if (pid && !lives(pid)) rmSync(busy, { force: true });
            await new Promise(done => setTimeout(done, 200));
        }
    }
    try {
        return await action();
    } finally {
        rmSync(busy, { force: true });
    }
}

// What CBMC writes about a check, and what it means in the words of contracts.h if that fails
const meanings = [
    [/^Check requires clause of contract contract::(\w+) .*/, "$1() is called, but this needs() isn't true then"],
    [/^Check ensures clause of contract .*/, "this gives() isn't true at the end"],
    [/^Check that the assigns clause of contract::(\w+) .*/, "$1() is called, but writes() doesn't have everything that it writes"],
    [/^Check that the frees clause of contract::(\w+) .*/, "$1() is called, but frees() doesn't have everything that it frees"],
    [/^Check that (.*) is (?:assignable|allowed by the assigns clause)$/, "$1 changes, but it isn't in writes()"],
    [/^Check that (.*) is freeable$/, "$1 is freed, but it isn't in frees()"],
    [/^Check invariant before entry for loop .*/, "keeps() isn't true when this loop begins, or lessens() is below 0"],
    [/^Check invariant after step for loop .*/, "keeps() isn't true after a pass of this loop, or lessens() is below 0 then"],
    [/^Check variant decreases after step for loop .*/, "lessens() doesn't get smaller in each pass of this loop"],
    [/^Check assigns clause inclusion for loop .*/, "writes() of this loop has something that the function may not write"],
    [/^(?:unwinding assertion loop|Check step was unwound for loop) .*/, "this loop has no LOOP, and more passes than CBMC tried"],
    [/^undefined function should be unreachable$/, "a function is called that has no code and no promise"],
    [/^ptr NULL or writable up to size$/, "writes() has something that isn't there, or that is smaller"],
    [/^CAR size is less than .*|^no offset bits overflow on CAR .*/, "writes() has something that can have any size here"],
    [/^__CPROVER_is_fresh (?:max allocation size|requires size) .*/, "object() has a size that can be too large"],
    [/^__CPROVER_\w+ does not conflict with other pointer predicate .*/, "there are two of object(), points() and within() for the same pointer"],
    [/^(?:lb|ub)(?: and ub)? pointers? must .*/, "within(low, p, high) needs low and high in the same object, in this order"],
    [/^assuming __CPROVER_was_freed\(ptr\) requires .*/, "gone(p) needs p in frees()"],
];

/** What it means that a check fails, and the same with its place */
function inWords(what, file, line, own) {
    const meaning = meanings.reduce((t, [from, to]) => t.replace(from, to), what).replaceAll("(signed long int)", "");
    return { meaning, text: `${file ? `${file}:${line}: ` : own}${meaning}` };
}

/** All checks of a program, or only the one that --stop-on-fail has found, which has no name there. As in failures(), but the numbers of the lines are
 *  behind the names of the functions there. */
const listed = text => [...text.matchAll(/^(?:Property (\S+)|Violated property):\n {2}(.*)\n {2}(.*)\n(.*)$/gm)].map(([, check, place, what, condition]) => {
    const path = place.match(/^file (\S+)/)?.[1] ?? "", line = place.match(/ line (\d+)/)?.[1], own = place.match(/ function (\w+)/)?.[1] ?? "", file = !path || path.startsWith("<") ? "" : relative(dirname(native), path);
    return { check, condition, file, line, ...inWords(what, file, line, own.startsWith("__CPROVER") ? "" : `${own}(): `) };
});

/** The checks that failed according to the output of CBMC: their names, their places and what they mean */
function failures(text) {
    const found = [];
    let file = "", own = "";
    for (const row of text.split("\n")) {
        const [, path, name] = row.match(/^(.+) function (\w+)$/) ?? [], [, check, line, what] = row.match(/^\[(\S+)\] (?:line (\d+) )?(.*): FAILURE$/) ?? [];
        // Functions of the C library have no file, and nobody knows those that CBMC has for promises.
        if (path) [file, own] = path.startsWith("<") ? ["", name.startsWith("__CPROVER") ? "" : `${name}(): `] : [relative(dirname(native), path), ""];
        if (check) found.push({ check, file, line, ...inWords(what, file, line, own) });
    }
    // If something else is wrong, too, a gives() is often only a consequence.
    const last = f => f.check.includes(".postcondition.") ? 2 : f.file ? 0 : 1;
    return found.sort((a, b) => last(a) - last(b));
}

// A structure has its members: "said" and "said.bit" have something in common.
const both = (all, x) => [...all].some(y => x === y || y.startsWith(`${x}.`) || x.startsWith(`${y}.`));

/** What is wrong with a proof with "any-tables" or "any-tails". Its facts about tables only depend on addresses, so they would stay true after a change. */
async function badlyKnown(unit, name, callees) {
    const macros = ["any-tables", "any-tails"].filter(o => o in unit.options(name)).map(o => `-D${o.toUpperCase().replace("-", "_")}`);
    const [open, any] = await Promise.all([[], macros].map(m => unit.preprocessed(m)));
    const wrong = [name, ...callees].filter(f => [...any.writes(f)].some(x => both(any.unknown(f, open), x)));
    return wrong.map(f => `${f}() changes something that a fact about any table is about`).join("\n");
}

/** What is wrong with a proof with "closed-tables" or "closed-input". It must not read an array that a called function changes and that is only in
 *  HIDDEN(). And such a function needs ALSO() for each closed fact about something that it changes. */
async function badlyClosed(unit, name, callees) {
    const [open, closed, facts] = await Promise.all([[], ["-DCLOSED_TABLES"], ["-DCLOSED_TABLES", "-DNAME_FACTS"]].map(m => unit.preprocessed(m)));
    const found = [], about = facts.facts(name, callees, true);
    if (!about.size) return "Nothing is closed in this file.";
    if ("closed-input" in unit.options(name)) {
        const changing = [name, ...callees].filter(f => [...open.writes(f)].some(x => /^(z\.kept|kept|part|in|input)$/.test(x)));
        if (changing.length) return `${changing.map(f => `${f}()`).join(", ")} can change the input`;
    }
    if (!("closed-tables" in unit.options(name))) return "";
    const seen = closed.seen(name, callees, about);
    // The address of the reader says nothing about what it contains.
    seen.delete("z");
    // CBMC only refuses it if the function changes something in HIDDEN() itself. Other changes would leave the fact as it was.
    for (const [fact, what] of about) if (seen.has(fact)) {
        for (const x of closed.changed(name, x => callees.includes(x), fact)) {
            if (x === fact || fact.startsWith(`${x}.`)) found.push(`${name}() sets ${fact} itself instead of checking it`);
            if (both(what, x)) found.push(`${name}() changes ${x} itself, which ${fact} is about`);
        }
    }
    for (const f of callees) {
        const all = open.writes(f), listed = closed.writes(f), members = open.writes(f, true);
        for (const x of all) if (!listed.has(x) && both(seen, x)) found.push(`${f}() changes ${x}, which is hidden`);
        for (const [fact, what] of about)
            if (seen.has(fact) && !listed.has(fact) && [...members].some(x => !["z", "said"].includes(x) && both(what, x))) found.push(`${f}() can change ${fact}`);
    }
    return found.join("\n");
}

/** What the solver gets at the same time for this part of a proof. Without "parts" and "z3", that is everything. Neighbors have much in common, so each part has
 *  checks that follow each other. Those in harness() belong together. All promises about a large table can need more than 20 GB with z3. So it proves one after
 *  the other, then what is about pointers, and then the rest. For write_some() (deflate-blocks.c), these two take a minute, but more than 25 minutes together.
 *  Whether the end is within reach is a question of its own, too, because the answer is an example and not a proof: z3 can give up if it has to find both. */
function groups(checks, z3, part, parts) {
    const own = checks.filter(check => check.startsWith("harness.")), others = checks.filter(check => !own.includes(check));
    const alone = check => !z3 || /\.(postcondition|loop_invariant_(base|step))\.\d+$/.test(check), pointer = check => /\.pointer_(dereference|arithmetic)\.\d+$/.test(check);
    const rest = others.filter(check => !alone(check));
    const all = [own, ...others.filter(alone).map(check => [check]), rest.filter(pointer), rest.filter(check => !pointer(check))].filter(group => group.length);
    const mine = all.filter((_, i) => Math.floor(i * parts / all.length) === part - 1);
    return z3 || !mine.length ? mine : [mine.flat()];
}

/** Smaller CBMC calls within one part. Keep the questions about reachability together. They need a witness, and it is
 *  the same run of the program that has to account for all its outcomes. The other checks each stand on their own. */
function batches(group, size) {
    if (!size || group.length <= size) return [group];
    const own = group.filter(check => check.startsWith("harness.")), others = group.filter(check => !check.startsWith("harness."));
    const result = own.length ? [own] : [];
    for (let at = 0; at < others.length; at += size) result.push(others.slice(at, at + size));
    return result;
}

/** A large group can fail before the solver starts. With a batch limit,
 *  retry smaller groups without changing the checks or the overall time.
 *  Reachability stays together, even when it is the only thing left. */
function divide(todo, group) {
    if (group.length < 2) return false;
    const split = batches(group, Math.ceil(group.length / 2));
    if (split.length < 2) return false;
    todo.unshift(...split);
    return true;
}

/** z3 gets what is about calculations with pointers apart from what is about accesses, and what the called functions need apart from the rest. For
 *  read_prefix_code() (vp8l-codes.c), the first two take 20 s, but more than 400 s together. For deflate_push() (deflate.c), the other two take less than two
 *  minutes, and more than 15 together. This doesn't change what a part has, so older results still count. */
const questions = group => [...Map.groupBy(group, check => check.match(/\.(pointer_\w+|precondition|loop_decreases\.\d+)/)?.[0]).values()];

/** Whether a function keeps its promise, what is wrong or how much was checked, the time and the memory in GB. "broken" means that nobody knows, because a
 *  program failed, and "large" that it needs more memory. */
async function prove(proof, { limit = Number(options.limit), memory = most, expect, ask } = {}) {
    const wrong = proof.unit.unchecked(proof.name) ?? await proof.unit.meddles(proof.name), folder = join(work, slug(proof.title));
    return wrong ? { good: false, text: wrong, seconds: 0, peak: 0 } : alone(folder, () => proveIn(folder, proof, { folder, limit, memory }, ask, expect));
}

/** The same in a folder of its own. With `ask`, it only looks for an earlier result, and with `expect` for a failure like that. */
async function proveIn(folder, { unit, name, only, part, parts }, limits, ask, expect) {
    const start = performance.now(), extra = unit.options(name), given = parameters(unit.functions.get(name).type);
    let peak = 0;
    const result = (good, text, more) => ({ good, text, seconds: (performance.now() - start) / 1000, peak, ...more });
    const hint = "separate" in extra ? "" : ' The option "separate" often helps if promises have many conditions.';
    const failed = ({ late, large, text }) => result(false, late ? `It takes more than ${limits.limit} s (--limit).${hint}` : large ? `It needs more than ${limits.memory} GB (--memory).${hint}` : text.slice(-3000), { broken: true, large });
    if ("choose" in extra && unit.about.get(name).length)
        return result(false, `gives() can't say something about ${unit.about.get(name).join(" ")}, which has only one value in this proof`);
    // Nobody would prove what this one needs for the other values.
    for (const callee of "choose" in extra ? unit.reached(name, extra.inline).used : []) {
        const needs = await unit.needs(callee), same = unit.chosen.get(name).filter(n => new RegExp(`\\b${n}\\b`).test(needs));
        if (same.length) return result(false, `${callee}() needs something about ${same.join(" ")}, which has only one value in this proof`);
    }
    const { used } = unit.reached(name, extra.inline), callees = [...used].filter(n => n !== name).sort(), pointers = [...used].filter(n => unit.pointers.has(n)).sort();
    // CBMC would take the same value after each call. That is a contradiction if they differ, and then everything is true.
    if (pointers.length) return result(false, `writes() needs pointer(p) for each pointer p: ${pointers.join(", ")}`);

    const changed = ("any-tables" in extra || "any-tails" in extra) && await badlyKnown(unit, name, callees), open = ("closed-tables" in extra || "closed-input" in extra) && await badlyClosed(unit, name, callees);
    if (changed || open) return result(false, changed || open);

    // The compiler only gets the function and what it needs. Of the functions that it calls, that is the promise.
    // First harness() asks whether any result is of each kind that the promise tells apart, and then whether the function gets to such an end.
    // choose() is only about the numbers in the own promise.
    const macros = macrosOf(unit, name, only);
    const source = await unit.preprocessed(macros), ends = source.ends(name), call = `${name}(${given.map(p => p.name).join(", ")})`, reach = what => `__CPROVER_assert(0, "${what}")`;
    const lines = [...given.map(argument), ...ends.length ? [`__typeof__(${call}) returned`, ...ends.map(e => `if (${e}) ${reach(some)}`), `returned = ${call}`, ...ends.map(e => `if (${e}) ${reach(end)}`)] : [call, reach(end)]];
    const harness = `void harness(void)\n{\n${lines.map(l => `\t${l};\n`).join("")}}\n`;
    // With "values", a promise can say more. Nobody has proven that if the function itself has no such proof.
    if ("values" in extra) {
        const others = await unit.preprocessed(macros.filter(m => m !== "-DVALUES")), more = callees.filter(f => !("values" in unit.options(f)) && source.promise(f) !== others.promise(f));
        if (more.length) return result(false, `Only proofs with "values" see all that is promised by ${more.join(", ")}. So the proof of that needs this option, too.`);
    }
    const promises = new Set([...unit.promises.keys()].filter(f => f !== name && !extra.inline?.includes(f)));
    const form = "separate" in extra ? separated : text => text;
    const checked = new Set((await Promise.all(callees.map(async f => await unit.checks(f, source.promise(f)) ? [f] : []))).flat());
    const needed = source.slice(harness, promises, { change: (whole, names) => {
        const text = [...names].some(n => promises.has(n)) ? withoutResults(whole, hidden) : whole;
        return [...names].some(n => checked.has(n)) ? withoutThem(form(text)) : form(text);
    } });
    const files = [["program.i", `${needed}# 1 "harness.c"\n${harness}`]], mentions = mentioned(files[0][1]);
    if (files[0][1].replace(`extern const int ${hidden};`, "").includes(hidden)) return result(false, 'Its promises say what tables contain. So it needs the option "open-steps", or "any-tables" if it only passes that on.');
    for (const { path, source } of libraries) {
        const needed = [...mentions].filter(f => source.functions.has(f)).join(" ");
        if (needed && basename(path) !== basename(unit.path)) files.push([`library-${basename(path, ".c")}.i`, source.slice(needed, new Set(), { change: form })]);
    }
    const change = (...what) => ["goto-instrument", ...what, "a.goto", "a.goto"], repair = (...what) => ["goto-instrument", ...what, "b.goto", "b.goto"];
    // The compiler would only guess the type of a function that nobody has declared. With -Wall and -Werror it refuses that.
    const steps = [["goto-cc", "-std=gnu11", "-Wall", "-Werror", "--function", "harness", ...files.map(([f]) => f), "-o", "a.goto"],
        // goto-instrument would take loops without LOOP for faults. So they have to be gone before it looks at the others.
        ...extra.unwind ? [change(...extra.unwind.flatMap(u => ["--unwindset", u]), "--unwinding-assertions")] : [],
        change("--drop-unused-functions"), change("--add-library"), change(...checks, ..."conversions" in extra ? ["--conversion-check"] : [])];
    // The call graph has every function of the same type for a call through a pointer. Only those that the program mentions can be called.
    const called = callees.filter(f => mentions.has(f));
    const contracts = ["goto-instrument", ...calculations.map(c => `--${c}-check`), "--dfcc", "harness", used.has(name) ? "--enforce-contract-rec" : "--enforce-contract", name, ...called.flatMap(p => ["--replace-call-with-contract", p])];
    // stayed() needs __CPROVER_was_freed(). For the promise of a called function, goto-instrument checks that the block is in frees(). But it
    // looks in the wrong list, which is always empty. So this check gets an empty body.
    const check = "__CPROVER_contracts_check_replace_ensures_was_freed_preconditions";
    const repairs = [repair("--remove-function-body", check), repair("--generate-function-body", check, "--generate-function-body-options", "nondet-return")];
    // --arrays-uf-always is much faster for large tables, which have promises with anything(). CBMC then only adds the facts about tables that it finds
    // relevant. If it misses one, it can report a failure that doesn't exist, but it can't miss a real one. That happened for the first keeps() about the
    // table in double_entries() (vp8l-codes.c), which z3 proves, and CaDiCaL too without this option.
    const z3 = "z3" in extra || "products" in extra, flat = "flat-tables" in extra, tables = !("z3" in extra || "no-tables" in extra || flat) && ("tables" in extra || (await unit.preprocessed()).anything.some(n => mentions.has(n)));
    // The program that CBMC gets has the addresses of everything in a list of changes in an array. CBMC only follows the elements of arrays with up to 64.
    // With more, each address could be any for it, and each change could hit every variable.
    const long = [name, ...callees].some(f => source.written(f) > 60) ? ["--max-field-sensitivity-array-size", "256"] : [];
    const command = ["cbmc", ...solver, ...long, ...tables ? ["--arrays-uf-always"] : flat ? ["--arrays-uf-never"] : [], ...z3 ? ["--z3"] : ["--sat-solver", "cadical"], "b.goto"];
    const ieee = "floats" in extra ? ["cbmc", ...solver, ...long, "--z3", "--fpa", "--external-smt2-solver", "./floats", "b.goto"] : null;
    // CBMC adds the facts about what is in memory only when the solver misses them. Most slow proofs take half of the time then, but those with large
    // tables take much longer. That is another way to the same result, so it isn't a part of the key.
    const lazy = z3 || tables || flat ? [] : ["--refine-arrays"];

    // The same words have the same proof. Comments and the numbers of lines don't matter.
    const key = createHash("sha256").update(JSON.stringify([edition, unit.path === faults && prover, await version("cbmc"), z3 && await version("z3"),
        files.map(([f, text]) => [f, plain(text)]), steps, contracts, repairs, command, ...ieee ? [ieee, floats, await version("z3")] : [],
        ...parts > 1 ? [part, parts, String(groups)] : [], ...expect ? [expect] : []])).digest("hex"), kept = join(folder, "proven");
    if (!options.again && !options.trace) for (const place of [kept, ...options.also.map(f => join(f, basename(folder), "proven"))].filter(existsSync)) {
        const before = readFileSync(place, "utf8"), [old, spent, verdict, ...lines] = before.split("\n"), [seconds, memory = 0] = spent.split(" ").map(Number);
        if (old !== key || !["proven", "refused"].includes(verdict)) continue;
        if (place !== kept) writeFileSync(kept, before);
        return result(verdict === "proven", lines.join("\n"), { known: true, seconds, peak: memory });
    }
    const other = options.results && join(options.results, key);
    if (other && !options.again && existsSync(other)) {
        const [verdict, ...lines] = readFileSync(other, "utf8").split("\n");
        return result(verdict === "proven", lines.join("\n"), { known: true, seconds: 0 });
    }
    if (ask) return result(false, "");
    // The messages about other functions have to name the right lines.
    const definite = (good, text) => {
        const done = result(good, text);
        if (other) writeFileSync(other, [good ? "proven" : "refused", text].join("\n"));
        else if (good || unit.path === faults) writeFileSync(kept, [key, `${done.seconds} ${peak.toFixed(1)}`, good ? "proven" : "refused", text].join("\n"));
        return done;
    };

    for (const [f, text] of files) writeFileSync(join(folder, f), text);
    if (ieee) writeFileSync(join(folder, "floats"), floats, { mode: 0o700 });
    for (const [i, step] of steps.entries()) {
        const done = await run(step, { folder });
        if (!i && done.code) return definite(false, done.text.replaceAll(`${dirname(native)}/`, "").split("\n").filter(l => l.includes(": error: ")).join("\n") || done.text.slice(-3000));
        if (done.code) return failed(done);
    }
    // The program itself knows whether any loop in it has LOOP. That has lessens(), and maybe keeps().
    const program = readFileSync(join(folder, "a.goto")), loops = program.includes("#spec_decreases") || program.includes("#spec_loop_invariant") ? ["--apply-loop-contracts"] : [];
    for (const [step, limit] of [[[...contracts, ...loops, "a.goto", "b.goto"], limits], ...repairs.map(r => [r, { folder }])]) {
        const done = await run(step, limit);
        peak = Math.max(peak, done.peak);
        if (done.code) return failed(done);
    }
    let plainly = false;
    async function solve(more, together, useFloats = false) {
        const until = performance.now() + limits.limit * 1000, left = () => (until - performance.now()) / 1000;
        let last, late = 0, sizes = extra["object-bits"] ?? (z3 ? ["8", "10", "9", "12"] : ["8", "9", "10", "12"]);
        // Some tables of a proof have an entry for each possible object. Small ones make it several times faster, and CBMC tells if they aren't enough.
        // Another size is also another chance for z3. If it gets many checks together, it needs seconds or has no answer after many minutes: for one group in
        // read_lengths() (vp8l-codes.c), it needs 3 s with 10 bits and more than 400 s with 8, and in read_first_lengths() it's the other way round. So after
        // two sizes, such a group gets divided. For a single check, the size matters less, but some need six minutes with each one.
        const patience = z3 ? Number(options.patience) * (together ? 1 : 8) : Infinity;
        ask: while (sizes.length) for (const bits of sizes) {
            const how = useFloats ? ieee : [...command.filter(x => !plainly || x !== "--arrays-uf-always"), ...plainly ? ["--refine-arrays"] : lazy];
            last = await run([...how, "--object-bits", bits, ...more], { ...limits, limit: left(), patience });
            peak = Math.max(peak, last.peak);
            if (last.text.includes("too many addressed objects")) sizes = sizes.filter(x => x !== bits);
            else if (!last.late || left() <= 0 || (together && ++late === Math.min(2, sizes.length))) break ask;
        }
        if (!useFloats && tables && !plainly && (last.large || last.text.includes("unexpected array expression"))) { plainly = true; return solve(more, together); }
        return last;
    }
    if (options.trace) {
        const { text } = await solve(["--property", options.trace, "--trace", "--trace-show-function-calls"]);
        return result(false, text.split("\n").filter(l => !/__CPROVER_contracts|^$|^-+$|write_set|__car|^State.*library/.test(l)).slice(-options.lines).join("\n"));
    }
    const batch = Number(extra.batch?.[0] ?? 0);
    if (expect) {
        const { code, text } = await run(["cbmc", ...solver, "--object-bits", "12", "--show-properties", "b.goto"], limits), all = listed(text);
        if (code || !all.length) return failed({ text });
        const like = all.filter(({ check, text }) => !check.startsWith("harness.") && new RegExp(expect).test(text)), names = like.map(({ check }) => check);
        const matching = !names.length ? [] : "z3" in extra ? groups(names, true, 1, 1).flatMap(questions) : [names];
        const todo = matching.flatMap(group => batches(group, batch));
        while (todo.length) {
            const group = todo.shift(), together = "z3" in extra && group.length > 1, done = await solve(["--stop-on-fail", ...group.flatMap(check => ["--property", check])], together);
            if (((together && done.late) || (batch && done.large)) && divide(todo, group)) continue;
            const [found] = listed(done.text.slice(done.text.lastIndexOf("\nViolated property:") + 1)), same = like.filter(({ check, text }) => group.includes(check) && text === found?.text);
            // CBMC can write the condition in a simpler form here. Then it's one of the checks at this place.
            const digest = found && createHash("sha256").update(found.condition).digest("hex");
            const failing = same.find(({ condition }) => condition === digest) ?? same[0];
            if (done.late || done.large || done.code !== (failing ? 10 : 0)) return failed(done);
            if (failing) return { ...definite(false, `${failing.text}\nHow this can happen: node native/proofs/memory/prove.mjs --trace ${failing.check} ${name}`), wrong: [failing] };
        }
        return definite(true, `none of ${names.length} checks like that`);
    }
    let asked = [[]];
    if ("z3" in extra || ieee || parts > 1 || batch) {
        const done = await run(["cbmc", ...solver, "--object-bits", "12", "--show-properties", "b.goto"], { ...limits, names: true }), all = [...done.text.matchAll(/^Property (\S+):$/gm)].map(m => m[1]);
        if (done.code || !all.includes("harness.assertion.1")) return failed(done);
        asked = groups(all, "z3" in extra, part, parts);
        if (!asked.length) return definite(true, "no checks");
        if ("z3" in extra) asked = asked.flatMap(questions);
        if (ieee) asked = asked.flatMap(group => [...Map.groupBy(group, check => check.startsWith("harness.")).values()]);
    }
    const found = [];
    let right = 0;
    for (const todo = asked.flatMap(group => batches(group, batch)); todo.length;) {
        const group = todo.shift(), together = "z3" in extra && group.length > 1 && !group[0].startsWith("harness.");
        const done = await solve(group.flatMap(check => ["--property", check]), together, ieee && !group[0].startsWith("harness."));
        if (((together && done.late) || (batch && done.large)) && divide(todo, group)) continue;
        const { code, text } = done, [, count, all] = text.match(/^\*\* (\d+) of (\d+) failed/m) ?? [];
        const now = failures(text), good = text.match(/: SUCCESS$/gm)?.length ?? 0;
        // CBMC ends with 10 if any check fails. After most failures it doesn't know the result of some other checks.
        if (done.late || done.large || code !== (now.length ? 10 : 0) || now.length !== Number(count) || now.every(f => [end, some].includes(f.meaning)) && now.length + good !== Number(all)) return failed(done);
        found.push(...now);
        right += good;
    }
    // The checks in harness() have to fail. If one at the end doesn't, nothing gets there. That is fine if there are no such results, but not for all sides.
    const wrong = found.filter(f => ![end, some].includes(f.meaning)), tried = asked.flat(), fails = i => found.some(f => f.check === `harness.assertion.${i}`);
    const sides = ends.length ? ends : [""], exists = (_, i) => fails(i + 1), any = sides.some(exists);
    const empty = !tried.length || tried.includes("harness.assertion.1") ? sides.filter((e, i) => !fails(i + ends.length + 1) && (exists(e, i) || !any)) : [];
    if (!wrong.length && empty.length)
        return definite(false, empty.map(e => e ? `Nothing gets to the end with ${e}, so a part of gives() is empty.` : "Nothing gets to the end, so all of its promises are empty.").join("\n"));
    if (!wrong.length) return definite(true, `${right} checks`);
    const example = `How this can happen: node native/proofs/memory/prove.mjs --trace ${wrong[0].check} ${name}`;
    return { ...definite(false, [...wrong.slice(0, options.lines).map(f => f.text), example].join("\n")), wrong };
}

/** The values of the macros for each proof of a function with these "cases", and what the compiler gets for one of them */
const kinds = (cases = []) => cases.reduce((before, c) => {
    const [x, count = 2] = c.split(":");
    return before.flatMap(b => Array.from({ length: Number(count) }, (_, i) => `${b} ${x}=${count - 1 - i}`.trim()));
}, [""]);
const defined = kind => kind.split(" ").filter(Boolean).map(x => "-D" + x);
/** What the compiler complains about, if it does */
const errors = text => text.split("\n").filter(l => /\berror\b/.test(l) && !l.includes("warnings being treated")).sort().filter((l, i, all) => l !== all[i - 1]);
/** The macros for a proof with these cases */
const macrosOf = (unit, name, only) => {
    const extra = unit.options(name);
    return [...defined([only, ...switches.filter(x => x in extra).map(x => x.toUpperCase().replaceAll("-", "_"))].join(" ")), ..."choose" in extra ? unit.chosen.get(name).map(n => `-DCHOSEN_${n}=~,`) : []];
};

/** Stop with all macros that get another meaning, in any of these files with these macros. */
async function oneMeaning(sets) {
    const found = new Map();
    await pool([...new Map(sets.map(s => [[s.unit.path, ...s.macros].join(" "), s])).values()], async ({ unit, macros }) => {
        for (const line of await unit.clashes(macros)) found.set(line, [...found.get(line) ?? [], [unit.title, ...macros].join(" ")]);
    });
    if (found.size) throw new Stop([...found].map(([line, where]) => `${line}\n    in ${where.sort().slice(0, 3).join(", ")}${where.length > 3 ? ` and ${where.length - 3} more` : ""}`).sort().join("\n"));
}

/** The proofs of these functions. With "cases" and "parts", one has several of them. */
const proofs = jobs => jobs.flatMap(job => {
    const { cases, parts: [count] = [1] } = job.unit.options(job.name), parts = options.trace || options.expect && job.unit.path !== faults ? 1 : Number(count);
    return kinds(cases).flatMap(only => Array.from({ length: parts }, (_, i) =>
        ({ ...job, only, part: i + 1, parts, title: [job.title, only, parts > 1 ? `part ${i + 1} of ${parts}` : ""].filter(Boolean).join(" ") })));
});

const savedTimes = () => readFileSync(slow, "utf8").matchAll(/^(\d+) (.*)$/gm);

/** Even a proof that no longer exists would take time away from a computer in share(). */
function checkTimes(all) {
    const titles = new Set(all.map(p => p.title)), times = [...savedTimes()], old = times.filter(([, , title]) => !titles.has(title));
    if (!old.length) return;
    if (!options.write) throw new Stop(["slow.txt names proofs that no longer exist (prove.mjs --missing --write).", ...old.map(([, , title]) => title)].join("\n"));
    writeFileSync(slow, times.filter(([, , title]) => titles.has(title)).map(([line]) => line + "\n").join(""));
}

/** The proofs of one part of --shard, the longest ones first. slow.txt has all that take more than half a minute, and shares them out by their time. The name of
 *  each other one decides about its part. So a new function doesn't move others to a part that has no results of them yet. With `known`, all parts have the
 *  results of these proofs, so their time doesn't count. */
function share(all, part, parts, known = new Set()) {
    const sums = Array(parts).fill(0), places = new Map();
    for (const [, seconds, title] of savedTimes()) {
        if (known.has(title)) continue;
        const least = sums.indexOf(Math.min(...sums));
        sums[least] += Number(seconds);
        places.set(title, { part: least, rank: places.size });
    }
    const place = ({ title }) => places.get(title) ?? { part: createHash("sha256").update(title).digest().readUInt32LE() % parts, rank: places.size };
    return all.filter(p => place(p).part === part - 1).sort((a, b) => place(a).rank - place(b).rank);
}

async function main() {
    const paths = [".", "svg", "vp8", "complete"].flatMap(folder => readdirSync(join(native, folder)).filter(f => f.endsWith(".c")).sort().map(f => join(native, folder, f)));
    const wanted = (name, file) => options.missing || options.slow || !names.length && !options.file.length || names.includes(name) || options.file.includes(file);
    units.push(...paths.map(path => new Unit(path)));
    // A file with such a macro can't be read. So these come first, and those with the options of a proof below.
    if (options.missing && !names.length) await oneMeaning([...units, new Unit(faults)].map(unit => ({ unit, macros: [] })));
    await pool(units, unit => unit.read(wanted));
    const test = await new Unit(faults).read(), all = new Map(), contained = new Map();
    // Nobody would prove these, but other proofs would rely on them.
    const lost = units.flatMap(u => [...u.promises].filter(([name, p]) => dirname(p.file) === here && !u.functions.has(name)).map(([name]) => name));
    if (lost.length) throw new Stop(`Promises in this folder have no proof: ${[...new Set(lost)].join(", ")}`);
    for (const f of readdirSync(join(here, "library")).filter(f => f.endsWith(".c")).sort()) {
        const unit = await new Unit(join(here, "library", f)).read();
        libraries.push({ path: unit.path, promises: unit.promises, source: await unit.preprocessed() });
    }
    // Each proof has the library next to it, and with that the promises of some headers. Another function with such a
    // name can't be linked, so the proofs of its whole file would fail.
    const twice = units.flatMap(u => libraries.flatMap(l => [...l.promises]).filter(([name, p]) => u.promises.has(name) && u.promises.get(name).id !== p.id)
        .map(([name, p]) => `${name}() has a promise in ${relative(native, u.promises.get(name).file)} and in ${relative(native, p.file)}. Give one of them another name.`));
    if (twice.length) throw new Stop([...new Set(twice)].join("\n"));
    for (const unit of units) {
        for (const [name, place] of unit.functions) {
            if (!unit.promises.has(name)) continue;
            if (!("trusted" in unit.options(name))) for (const f of unit.reached(name).contained) {
                const id = unit.functions.get(f)?.id;
                if (id) contained.set(id, (contained.get(id) ?? new Set()).add(name));
            }
            // A function of a header is proven once, and once more where its promise says what the results are.
            const id = `${name} ${place.id} ${unit.means(name)}`;
            if (!all.has(id) || basename(unit.path, ".c") === basename(place.file).replace(/\.\w+$/, "")) all.set(id, { unit, name, place });
        }
    }
    // Several files can have a function with the same name.
    const jobs = [...all.values()].map(job => ({ ...job, file: relative(native, job.unit.means(job.name) ? job.unit.path : job.place.file) })).map(job => ({ ...job, title: `${job.name} (${job.file})` }));
    const having = option => jobs.filter(j => option in j.unit.options(j.name)), trusted = having("trusted"), formula = having("formula");
    const byCbmc = j => !trusted.includes(j) && !formula.includes(j);
    const checked = [...test.functions].filter(([, { file }]) => resolve(file) === faults).map(([n]) => n).filter(n => test.promises.has(n) && !("trusted" in test.options(n)));
    if (options.missing) {
        const read = new Set(units.flatMap(u => [...u.functions].map(([name, { file }]) => `${name} (${relative(native, file)})`))), unread = new Set((await pool(units, u => u.unseen())).flat()).difference(read);
        if (names.length) {
            const lines = new Set(), lost = [];
            for (const name of names) {
                const places = units.filter(u => u.functions.has(name)).map(u => u.functions.get(name));
                const other = [...unread].filter(f => f.startsWith(`${name} (`));
                if (!places.length && !other.length) throw new Stop(`There is no function ${name}()`);
                lost.push(...other.map(f => `${f} is only compiled: the proofs read other code`));
                for (const { file, id } of places) {
                    const title = `${name} (${relative(native, file)})`, job = jobs.find(j => j.place.id === id);
                    if (!job && !contained.has(id)) lost.push(`${title} has no proof`);
                    else lines.add(job ? `${title} ${trusted.includes(job) ? "has a promise that is trusted" : "has its own promise"}` : `${title} is a part of the proofs of ${[...contained.get(id)].sort().join(" ")}`);
                }
            }
            for (const line of lines) console.log(line);
            if (lost.length) throw new Stop([...new Set(lost)].join("\n"));
            return;
        }
        const current = proofs(jobs.filter(byCbmc));
        await oneMeaning([...current, ...proofs(checked.map(name => ({ unit: test, name, title: name })))]
            .flatMap(({ unit, name, only }) => [macrosOf(unit, name, only), defined(only)].map(macros => ({ unit, macros }))));
        checkTimes(current);
        const seen = new Set([...contained.keys(), ...jobs.map(j => j.place.id)]), promised = seen.size, lines = [];
        for (const unit of units) {
            const without = [...unit.functions].filter(([, place]) => !seen.has(place.id));
            for (const [, place] of without) seen.add(place.id);
            if (without.length) lines.push(`${unit.title}: ${without.map(([n]) => n).sort().join(" ")}`);
        }
        const hidden = [], listed = list => list.map(j => jobs.some(other => other !== j && other.name === j.name) ? j.title : j.name).sort().join(" ");
        for (const job of jobs) {
            const { unit, name } = job;
            if (unit.says) continue;
            const same = units.filter(u => u !== unit && !u.says && u.promises.get(name)?.id === unit.promises.get(name).id), needs = await unit.needs(name);
            if ((await Promise.all(same.map(u => u.needs(name)))).some(n => n !== needs)) hidden.push(job);
        }
        const now = [...lines, ...unread.size ? [`only compiled: ${[...unread].sort().join(" ")}`] : [], `trusted: ${listed(trusted)}`, `formulas.mjs: ${listed(formula)}`, `hidden: ${listed(hidden)}`].join("\n") + "\n", before = existsSync(list) ? readFileSync(list, "utf8") : "";
        console.log(`${jobs.length} functions with a promise, ${contained.size} inside of them, ${seen.size - promised} without a proof, ${trusted.length} promises are trusted, ${hidden.length} need more in their own file`);
        if (options.write) return writeFileSync(list, now);
        if (now === before) return;
        const entries = text => new Set(text.split("\n").flatMap(l => { const [file, functions = ""] = l.split(": "); return functions.split(/ (?!\()/).filter(Boolean).map(f => `${file}: ${f}`); }));
        const [is, was] = [now, before].map(entries);
        throw new Stop(["unproven.txt isn't up to date (prove.mjs --missing --write).", ...[...is.difference(was)].map(x => `now without a proof: ${x}`), ...[...was.difference(is)].map(x => `no longer: ${x}`)].join("\n"));
    }
    if (options.slow) {
        const times = proofs(jobs.filter(byCbmc)).map(({ title }) => ({ title, known: join(work, slug(title), "proven") })).filter(p => existsSync(p.known)).map(p => ({ ...p, seconds: Math.round(parseFloat(readFileSync(p.known, "utf8").split("\n")[1])) }));
        return writeFileSync(slow, times.filter(t => t.seconds >= 30).sort((a, b) => b.seconds - a.seconds || (a.title < b.title ? -1 : 1)).map(t => `${t.seconds} ${t.title}\n`).join(""));
    }
    let chosen = jobs.filter(j => wanted(j.name, j.file));
    const unknown = names.filter(n => !chosen.some(j => j.name === n));
    if (unknown.length) throw new Stop(`No promise for ${unknown.join(", ")}`);
    chosen = proofs(chosen.filter(byCbmc));
    const [part, parts] = options.shard.split("/").map(Number), known = new Set();
    if (parts > 1 && options.also.length) await pool(chosen, async proof => { if ((await prove(proof, { ask: true })).known) known.add(proof.title); });
    chosen = share(chosen, part, parts, known);
    if (!chosen.length) throw new Stop("Nothing to prove");
    if (!options.trace) {
        if (!checked.length) throw new Stop("faults.c: nothing is there");
        const results = await pool(proofs(checked.map(name => ({ unit: test, name, title: name }))), async proof => ({ ...proof, ...await prove(proof, { limit: 120 }) }));
        for (const name of checked) {
            const cases = results.filter(r => r.name === name);
            if (cases.some(r => r.broken) || cases.every(r => r.good) === name.startsWith("bad_")) throw new Stop(`The prover is wrong about ${name} in faults.c: ${cases.map(r => r.text).join("\n")}`);
        }
    }
    const broken = [], close = [], long = [], tell = (proof, { good, text, seconds, peak, known, wrong = [] }) => {
        const time = (known ? "as before" : `${seconds.toFixed()} s`) + (peak >= 1 ? `, ${peak.toFixed(1)} GB` : "");
        if (peak > 0.9 * CI_MEMORY) close.push(proof.title);
        if (seconds > 0.5 * Number(options.limit)) long.push(`${proof.title} (${seconds.toFixed()} s)`);
        console.log(good ? `proven ${proof.title}: ${text} (${time})` : `FAILED ${proof.title} (${time})\n${text.replace(/^/gm, "    ")}`);
        if (good) return;
        broken.push(proof.title);
        // GitHub shows these next to the code.
        if (process.env.GITHUB_ACTIONS) for (const { file, line, meaning } of wrong.filter(f => f.file).slice(0, 5)) console.log(`::error file=${file},line=${line},title=${proof.title}::${meaning.replaceAll("%", "%25")}`);
    };
    // Each proof has the same share of the memory. Those that need more run again at the end, with half as many at the same time, and so on.
    for (let rest = chosen, jobs = Number(options.jobs); rest.length; jobs = Math.ceil(jobs / 2)) {
        const memory = jobs > 1 ? Math.min(most, room / jobs) : most, large = [];
        await pool(rest, async proof => {
            if (options.expect && broken.length) return;
            const result = await prove(proof, { memory, expect: options.expect });
            if (result.large && memory < most) large.push(proof);
            else tell(proof, result);
        }, jobs);
        rest = large;
    }
    console.log(`${chosen.length - broken.length} of ${chosen.length} functions keep their promises${broken.length ? `. There is no proof for ${broken.join(", ")}` : ""}`);
    if (close.length) console.log(`CI has ${CI_MEMORY} GB for a proof. That is not enough for these, or only just: ${close.join(", ")}`);
    if (long.length) {
        const warning = `These took more than half of the ${options.limit} s that a proof has: ${long.join(", ")}`;
        console.log(warning);
        if (process.env.GITHUB_ACTIONS) console.log(`::warning title=Slow proofs::${warning}`);
    }
    if (broken.length) process.exitCode = 1;
}

try {
    await main();
} catch (error) {
    if (!(error instanceof Stop)) throw error;
    console.error(error.message);
    process.exit(1);
}
