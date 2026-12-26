// Prove with CBMC that functions keep their promises about memory.
//
//   prove.mjs [NAME...]         all functions with a PROMISE, or only these. Several files can
//                               have one with the same name.
//   prove.mjs --file FILE       those of this file, e.g. svg/path.c (can be repeated)
//   prove.mjs --shard 2/4       the second quarter of them, for several computers
//   prove.mjs --missing         compare the functions that no proof reaches with unproven.txt,
//                               --write to change the list
//   prove.mjs --trace PROPERTY NAME
//                               how it can fail, e.g. --trace read_row.pointer_dereference.3 read_row
//
// --jobs N at the same time, --limit SECONDS (1800) and --memory GB (6) for each function, --again for
// what is proven already, --lines N (30) of what is wrong.
//
// Each function gets any arguments which it accepts according to its PROMISE in the source, and
// static variables have any value. The proof covers every read and write of the code, integer
// overflows, and that its loops end. Calls of functions with a PROMISE count as if they did
// anything which that allows. Functions without one are part of the proofs of their callers. So
// the promises are the only thing that the proofs share.
//
// A promise that nothing can satisfy would make everything true. So the end of each function also
// has to be within reach. faults.c has faults that have to be found first.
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
// - "z3" also proves the rest with z3. It is much better than CaDiCaL at promises about what tables
//   contain, and much worse at most other ones.
// - "choose" is for functions that look something up in a large table (see contracts.h).
// - "no-tables" is for functions in files with large tables which don't look into them, or only
//   into small ones. They can need a small part of the time and memory then.
// - "closed-tables" hides what the tables of zlib-reader.c contain, and "closed-lists" some more
//   (see zlib-codes.h). "closed-input" hides the bytes that it reads (see zlib-says.h).
// - "cases X" proves the function twice, with the macro X as 1 and as 0, "cases X:3" also with 2.
//   That is much faster if promises tell kinds of data apart. X stands for a condition that
//   doesn't change during the function, and all parts of these promises have to say themselves
//   which kind they are for.
// - "conversions" also proves that numbers fit where the function converts them to integers. In
//   svg/, only functions with this option may convert numbers with a fractional part.
// - "trusted" takes the promise without a proof. It is for tiny functions with a fact that CBMC
//   can't express, such as that all pointers in a list are valid, and as long as nobody has proven
//   a promise that others need. --missing names them, and it also lists what only they contain.
//   With a name like open_x, it tells what the last call has left behind in a structure that
//   nobody else changes. That is true because each function with open_x() has to end with
//   check_x(), which needs the same, or has to free the structure.
//
// Some promises in headers need more in their own file, with a macro that only this one defines.
// Its functions keep it true for a structure from one call to the next, but nobody proves it in
// other files. --missing names these promises as "hidden". What other files see of gives() has to
// follow from what this file proves. jpeg-reader.c has a proof of that, but for the others only
// people make sure of it.
import { spawn } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism } from "node:os";
import { basename, dirname, join, relative, resolve } from "node:path";
import { parseArgs } from "node:util";

const here = import.meta.dirname, native = resolve(here, "../.."), build = resolve(process.env.BUILD_DIR ?? join(native, "../build/native")), work = join(build, "memory");
const end = "the end is within reach", list = join(here, "unproven.txt"), slug = text => text.replace(/\W/g, "-"), inside = (file, folder) => file.startsWith(folder + "/");
const compile = ["goto-cc", "-DCBMC", "-DNDEBUG", "-std=gnu11", "-include", join(here, "wasm32.h"), ...[here, native,
    ...["avif/prefix/include", "font"].map(f => join(build, f))].flatMap(f => ["-I", f])];
// What has to be true about all code. goto-instrument adds this before the promises. What they read
// and calculate themselves isn't checked: if something isn't there, its value is unknown, so nobody
// can prove or learn anything from it. These checks would take most of the time.
const checks = ["--bounds-check", "--pointer-check", "--pointer-overflow-check", "--signed-overflow-check", "--div-by-zero-check", "--undefined-shift-check",
    "--pointer-primitive-check"];
const solver = ["--no-standard-checks", "--malloc-may-fail", "--malloc-fail-null", "--unwinding-assertions", "--no-self-loops-to-assumptions", "--slice-formula"];

// Options without a value, which the code can see as ANY_LOADS and so on
const switches = ["values", "any-loads", "bytewise", "products", "choose", "closed-tables", "closed-lists", "closed-input"], known = ["inline", "unwind", "object-bits", "trusted", "cases", "conversions", "no-tables", "z3", ...switches];

// Several runs at the same time can share the folder with the results. Each one compiles all files into a folder
// of its own, and see alone().
mkdirSync(work, { recursive: true });
const compiled = mkdtempSync(join(work, "run-"));
process.on("exit", () => rmSync(compiled, { recursive: true, force: true }));
// What the proofs assume about libraries. A file with the name of the unit has no part in its own proofs.
const library = new Map(readdirSync(join(here, "library")).filter(f => f.endsWith(".c")).sort().map(f => [basename(f, ".c"), join(compiled, `library-${basename(f, ".c")}.goto`)]));

const { values: options, positionals: names } = parseArgs({ allowPositionals: true, options: {
    file: { type: "string", multiple: true, default: [] }, shard: { type: "string", default: "1/1" }, missing: { type: "boolean" }, write: { type: "boolean" }, trace: { type: "string" },
    again: { type: "boolean" }, jobs: { type: "string", default: String(availableParallelism()) }, limit: { type: "string", default: "1800" },
    memory: { type: "string", default: "6" }, lines: { type: "string", default: "30" },
} });

class Stop extends Error {}

/** Programs that run now. Each has a group of its own with the programs that it starts, as CBMC does with z3. They have to end together. */
const running = new Set(), stop = child => { try { process.kill(-child.pid, "SIGKILL"); } catch { /* It has ended. */ } };
for (const signal of ["SIGINT", "SIGTERM", "SIGHUP"]) process.once(signal, () => { running.forEach(stop); process.exit(1); });

/** Run a program: whether it ended well, everything it printed, and whether it took too long */
function run(command, { folder, limit, memory } = {}) {
    if (memory) command = ["prlimit", `--as=${memory * 2 ** 30}`, ...command];
    return new Promise((done, fail) => {
        const child = spawn(command[0], command.slice(1), { cwd: folder, stdio: ["ignore", "pipe", "pipe"], detached: true }), out = [], errors = [];
        let late = false;
        const timer = limit && setTimeout(() => { late = true; stop(child); }, limit * 1000);
        running.add(child);
        child.stdout.on("data", d => out.push(d));
        child.stderr.on("data", d => errors.push(d));
        child.on("error", fail);
        child.on("close", code => {
            clearTimeout(timer);
            running.delete(child);
            stop(child);
            done({ code: late ? 1 : code ?? 1, late, text: late ? "error: it takes too long" : Buffer.concat([...out, ...errors]).toString() });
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
async function pool(items, action) {
    const all = [...items], results = [];
    let next = 0;
    await Promise.all(Array.from({ length: Math.min(Number(options.jobs), all.length) }, async () => {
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

/** The text of what a promise needs or gives, from an outline */
function textOf(promise, part) {
    const texts = [];
    JSON.stringify(promise.namedSub[part] ?? null, (key, value) => {
        if (value?.id === "string_constant") texts.push(value.namedSub.value.id);
        return value;
    });
    return texts.join("\n");
}

/** A C file with everything that it includes: its functions, and which of them call which */
class Unit {
    functions = new Map(); promises = new Map(); needs = new Map(); about = new Map(); calls = new Map(); pointers = new Set(); numbers = []; error = null;
    constructor(path) { this.path = path; this.title = relative(native, path); }

    async read() {
        const out = join(compiled, `${slug(this.title)}.goto`);
        // The outline only has the texts of needs() and gives() (see contracts.h).
        const { code, text } = await run([...compile, "-DOUTLINE", "-c", this.path, "-o", out]);
        if (code) {
            this.error = text.split("\n").filter(l => l.includes("error")).slice(0, 5).join("\n") || text.slice(-500) || "it doesn't compile";
            return this;
        }
        const table = await symbols(out);
        this.numbers = Object.keys(table).filter(n => n.startsWith("anything_")).map(n => n.slice("anything_".length));
        for (const [name, symbol] of Object.entries(table)) {
            if (symbol.type.id !== "code" || symbol.isType) continue;
            const file = symbol.location.file ? resolve(symbol.location.file) : "", line = Number(symbol.location.line ?? 0), place = { file, line, id: `${file}:${line}` };
            if (name.startsWith("contract::")) {
                const own = name.slice(10);
                this.promises.set(own, place);
                // The numbers from anything() in gives()
                this.needs.set(own, textOf(symbol.type, "#spec_requires"));
                this.about.set(own, new Set((textOf(symbol.type, "#spec_ensures").match(/\w+/g) ?? []).filter(n => this.numbers.includes(n))));
                if (written(symbol.type).some(type => type.id === "pointer")) this.pointers.add(own);
            } else if (symbol.prettyValue && inside(file, native) && (dirname(this.path) === here || !inside(file, here))) {
                // A parameter x of f which hides a variable has the name f$$x there.
                this.functions.set(name, { ...place, type: symbol.prettyType.replaceAll(`${name}$$`, "") });
            }
        }
        if (dirname(this.title) === "svg") {
            const { text } = await run(["cbmc", "--no-standard-checks", "--conversion-check", "--show-properties", out]);
            for (const [, name] of text.matchAll(/function (\w+)\n.* on float to \w+ integer type conversion/g)) {
                if (this.functions.has(name) && !("conversions" in this.options(name)))
                    this.error = `${name}() converts a number to an integer. Use limited() or limited_between(), or the option "conversions".`;
            }
        }
        for (const [, caller, callee] of (await run(["goto-instrument", "--call-graph", out])).text.matchAll(/^(\w+) -> (\w+)$/gm))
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

    /** The source of a function, without its last line */
    source(name) {
        const { file, line } = this.functions.get(name), lines = readFileSync(file, "utf8").split("\n").slice(line - 1);
        return lines.slice(0, lines.indexOf("}")).join("\n");
    }

    /** Whether something is wrong with the trusted open_x() that a proof uses: check_x() has to be the end after it, and to need everything that it gives. */
    unchecked(name) {
        for (const user of [name, ...this.reached(name).contained]) {
            for (const open of [...this.calls.get(user) ?? []].filter(f => f.startsWith("open_") && this.promises.has(f) && "trusted" in this.options(f))) {
                const check = open.replace("open", "check"), needed = this.functions.has(check) ? this.source(check) : "";
                const left = this.source(open).split("\n").map(l => l.replace(/\bgives\b/, "needs")).filter(l => /\bneeds\b/.test(l) && !needed.includes(l));
                if (left.length) return `${check}() doesn't need all that ${open}() gives:\n${left.join("\n")}`;
                const [, given = "", rest = ""] = this.source(user).match(new RegExp(`\\n\\t${open}\\((.*)\\);\\n([^]*)`)) ?? [], body = "\n" + rest.replace(/\n\treturn [^()]*;$/, "");
                if (/\breturn\b/.test(body) || ![`\n\t${check}(${given});`, `\n\tfree(${given.split(", ").pop()});`].some(last => body.endsWith(last)))
                    return `${user}() has to end with ${check}(${given}), without a return in front of it`;
            }
        }
        return null;
    }

    /** The numbers from anything() for which the own proof of a function looks at only one value. A macro could hide choose(). Then it may be any of them. */
    chosen(name) {
        const { file, line } = this.promises.get(name), rest = readFileSync(file, "utf8").split("\n").slice(line - 1), end = rest.findIndex(l => /^(\{|\);)/.test(l));
        const found = [...rest.slice(0, end + 1).join("\n").matchAll(/\bchoose\((\w+),/g)].map(m => m[1]);
        return found.length ? found : this.numbers;
    }

    /** The comment with "Proof:" before a function or its promise */
    options(name) {
        const found = {};
        for (const place of [this.functions.get(name), this.promises.get(name)]) {
            if (!place) continue;
            const lines = readFileSync(place.file, "utf8").split("\n").slice(0, place.line), blank = Math.max(0, lines.findLastIndex(l => !l.trim()));
            const text = lines.slice(blank).map(l => l.trim().replace(/^\*+/, "")).join(" ").match(/Proof:(.*?)\*\//)?.[1];
            for (const option of text?.split(";") ?? []) {
                const [key, ...values] = option.trim().split(/\s+/);
                if (!known.includes(key)) throw new Stop(`${name}: unknown option for the proof: ${key}`);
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

/** Whether a function keeps its promise, what is wrong or how much was checked, and the time. "broken" means that nobody knows, because a program failed. */
async function prove(unit, name, title = name, limit = Number(options.limit)) {
    const wrong = unit.unchecked(name);
    if (wrong) return { title, good: false, broken: false, text: wrong, seconds: 0 };
    const cases = (unit.options(name).cases ?? []).flatMap(c => {
        const [x, count = 2] = c.split(":");
        return Array.from({ length: Number(count) }, (_, i) => `${x}=${count - 1 - i}`);
    });
    if (!cases.length) return { title, ...await proveCase(unit, name, title, "", limit) };
    const parts = [];
    for (const c of cases) parts.push(await proveCase(unit, name, title, c, limit));
    return { title, good: parts.every(p => p.good), broken: parts.some(p => p.broken), text: parts.map((p, i) => `${cases[i]}: ${p.text}`).join("; "),
        seconds: parts.reduce((sum, p) => sum + p.seconds, 0) };
}

/** The inside of each call of f in a text */
function inside_calls(text, f) {
    return text.split(new RegExp(`\\b${f} ?\\(`)).slice(1).map(rest => {
        let depth = 1, end = 0;
        while (depth && end < rest.length) depth += { "(": 1, ")": -1 }[rest[end++]] ?? 0;
        return rest.slice(0, end - 1);
    });
}

/** What is wrong with a proof with "closed-tables". It must not read an array that a called function
 * changes and that is only in HIDDEN(). And such a function needs ALSO() for each closed fact about
 * something that it changes. */
async function badly_closed(unit, name, callees) {
    const lists = "closed-lists" in unit.options(name) ? ["-DCLOSED_LISTS"] : [];
    const texts = {}, words = text => new Set([...text.replace(/(sizeof|__builtin_offsetof) ?\([^()]*\)/g, "").replace(/\((\w+)\)(?=->|\.)/g, "$1").matchAll(/(?<![\w.>])[a-z_]\w*(?:(?:->|\.)[a-z_]\w*)?/gi)].map(([w]) => w.replace("->", ".")).filter(w => !/^([A-Z_]+|u?int\d*_t|int|unsigned|const|void|size_t|sizeof|__\w+)$/.test(w)));
    // A whole structure has its members.
    const both = (all, x) => [...all].some(y => x === y || y.startsWith(`${x}.`) || x.startsWith(`${y}.`));
    for (const [kind, ...macros] of [["open"], ["closed", "-DCLOSED_TABLES", ...lists], ["facts", "-DCLOSED_TABLES", "-DNAME_FACTS"]])
        texts[kind] = (await run([...compile, ...macros, "-E", "-P", unit.path])).text;
    const promise = (kind, f) => {
        const from = texts[kind].search(new RegExp(`^(?:.*[ *])?${f}\\(`, "m")), rest = texts[kind].slice(from);
        return from < 0 ? "" : rest.slice(0, rest.search(/\n\{|;\n/));
    };
    const changes = (kind, f) => words(inside_calls(promise(kind, f), "__CPROVER_assigns").join(" "));
    const facts = new Map(inside_calls(texts.facts, "fact_about").map(x => [x.slice(0, x.indexOf(",")), words(x.slice(x.indexOf(",")))])), found = [];
    if (!facts.size) return "nothing is closed";
    if ("closed-input" in unit.options(name)) {
        const changing = [name, ...callees].filter(f => [...changes("open", f)].some(x => /^(z\.kept|kept|part|in|input)$/.test(x)));
        if (changing.length) return `${changing.join(", ")} can change the input`;
    }
    if (!("closed-tables" in unit.options(name))) return "";
    const source = texts.closed.slice(texts.closed.search(new RegExp(`^${name}\\(`, "m"))), read = [source.slice(0, source.indexOf("\n}")), ...callees.map(f => promise("closed", f))]
        .map(text => inside_calls(text, "__CPROVER_assigns").reduce((left, x) => left.replace(x, ""), text)), seen = words(read.join(" "));
    // The address of the reader says nothing about what it contains.
    seen.delete("z");
    for (const f of callees) {
        const all = changes("open", f), listed = changes("closed", f);
        for (const x of all) if (!listed.has(x) && both(seen, x)) found.push(`${f}() changes ${x}, which is hidden`);
        for (const [fact, about] of facts)
            if (seen.has(fact) && !listed.has(fact) && [...all].some(x => !["z", "said"].includes(x) && both(about, x))) found.push(`${f}() can change ${fact}`);
    }
    return found.join("\n");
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

function proveCase(unit, name, title, only, limit) {
    const folder = join(work, slug(title) + only);
    return alone(folder, () => proveIn(folder, unit, name, title, only, limit));
}

async function proveIn(folder, unit, name, title, only, limit) {
    const start = performance.now(), extra = unit.options(name), given = parameters(unit.functions.get(name).type);
    const result = (good, text, broken = false) => ({ good, text, broken, seconds: (performance.now() - start) / 1000 }), limits = { folder, limit, memory: Number(options.memory) };
    const chosen = "choose" in extra ? unit.chosen(name) : [], about = chosen.filter(n => unit.about.get(name).has(n));
    if (about.length) return result(false, `gives() can't say something about ${about.join(" ")}, which has only one value in this proof`);
    writeFileSync(join(folder, "harness.c"), `${unit.numbers.map(n => `#define CHOSEN_${n} ${Number(chosen.includes(n))}\n`).join("")}#include "${unit.path}"\nvoid harness(void)\n{\n${given.map(p => `\t${p.text};\n`).join("")}`
        + `\t${name}(${given.map(p => p.name).join(", ")});\n\t__CPROVER_assert(0, "${end}");\n}\n`);
    const macros = [...only ? [only] : [], ...switches.filter(x => x in extra).map(x => x.toUpperCase().replaceAll("-", "_"))].map(x => "-D" + x);
    const steps = [[...compile, ...macros, "--function", "harness", "harness.c", ...[...library].filter(([n]) => n !== basename(unit.path, ".c")).map(([, p]) => p), "-o", "a.goto"]];
    // goto-instrument would take loops without LOOP for faults. So they have to be gone before it looks at the others.
    if (extra.unwind) steps.push(["goto-instrument", ...extra.unwind.flatMap(u => ["--unwindset", u]), "--unwinding-assertions", "a.goto", "a.goto"]);
    const { used } = unit.reached(name, extra.inline), callees = [...used].filter(n => n !== name).sort(), pointers = [...used].filter(n => unit.pointers.has(n)).sort();
    const open = "closed-tables" in extra || "closed-input" in extra ? await badly_closed(unit, name, callees) : "";
    if (open) return result(false, open);
    // CBMC would take the same value after each call. That is a contradiction if they differ, and then everything is true.
    if (pointers.length) return result(false, `writes() needs pointer(p) for each pointer p: ${pointers.join(", ")}`);
    // Only the promises of these functions count. Preparing their code too can take minutes.
    for (const step of [callees.flatMap(p => ["--remove-function-body", p]), ["--drop-unused-functions"], ["--add-library"], [...checks, ..."conversions" in extra ? ["--conversion-check"] : []]])
        steps.push(["goto-instrument", ...step, "a.goto", "a.goto"]);
    for (const step of steps) {
        const { code, text } = await run(step, { folder });
        if (code) return result(false, text.slice(-3000), true);
    }
    // The program itself knows whether any loop in it has LOOP, also one that comes from a macro or from library/. That has lessens(), and maybe keeps().
    const program = readFileSync(join(folder, "a.goto")), loops = program.includes("#spec_decreases") || program.includes("#spec_loop_invariant") ? ["--apply-loop-contracts"] : [];
    const contracts = await run(["goto-instrument", "--dfcc", "harness", used.has(name) ? "--enforce-contract-rec" : "--enforce-contract", name,
        ...callees.flatMap(p => ["--replace-call-with-contract", p]), ...loops, "a.goto", "b.goto"], limits);
    if (contracts.code) return result(false, contracts.text.slice(-3000), true);
    // stayed() needs __CPROVER_was_freed(). For the promise of a called function, goto-instrument checks that the block is in frees(). But it
    // looks in the wrong list, which is always empty. So this check gets an empty body.
    const check = "__CPROVER_contracts_check_replace_ensures_was_freed_preconditions";
    for (const step of [["--remove-function-body", check], ["--generate-function-body", check, "--generate-function-body-options", "nondet-return"]]) {
        const { code, text } = await run(["goto-instrument", ...step, "b.goto", "b.goto"], { folder });
        if (code) return result(false, text.slice(-3000), true);
    }
    // --arrays-uf-always is much faster for files with large tables, which use anything(). CBMC then only adds the facts about
    // tables that it finds relevant. If it misses one, it can report a failure that doesn't exist, but it can't miss a real one.
    // That happened for the first keeps() about the table in double_entries() (vp8l-codes.c), which z3 proves, and CaDiCaL too without this option.
    const z3 = "z3" in extra || "products" in extra, tables = [...unit.about.values()].some(a => a.size);
    const command = ["cbmc", ...solver, ...tables && !("z3" in extra) && !("no-tables" in extra) ? ["--arrays-uf-always"] : [], ...z3 ? ["--z3"] : ["--sat-solver", "cadical"], "b.goto"];
    async function solve(...more) {
        let last;
        // Some tables of a proof have an entry for each possible object. Small ones make it several times faster, and CBMC tells if they aren't enough.
        for (const bits of extra["object-bits"] ?? ["8", "9", "10", "12"]) {
            last = await run([...command, "--object-bits", bits, ...more], limits);
            if (!last.text.includes("too many addressed objects")) break;
        }
        return last;
    }
    if (options.trace) {
        const { text } = await solve("--property", options.trace, "--trace", "--trace-show-function-calls");
        return result(false, text.split("\n").filter(l => !/__CPROVER_contracts|^$|^-+$|write_set|__car|^State.*library/.test(l)).slice(-options.lines).join("\n"));
    }
    // The same program needs no second proof.
    const key = createHash("sha256").update(readFileSync(join(folder, "b.goto"))).update(JSON.stringify([version, command])).digest("hex"), done = join(folder, "proven");
    if (!options.again && existsSync(done)) {
        const [old, text] = readFileSync(done, "utf8").split("\n");
        if (old === key) return result(true, `${text}, as before`);
    }
    const { code, text } = await solve(), lines = text.split("\n"), failures = lines.filter(l => l.endsWith(": FAILURE")), count = text.match(/\*\* 1 of (\d+) failed/);
    if (code === 10 && count && failures.length === 1 && failures[0].includes(end)) {
        writeFileSync(done, `${key}\n${count[1] - 1} checks`);
        return result(true, `${count[1] - 1} checks`);
    }
    if (code === 0) return result(false, "nothing reaches the end");
    // CBMC ends with 10 if it has found a way to break a promise.
    return result(false, lines.filter(l => failures.includes(l) && !l.includes(end) || l.includes("rror")).slice(0, options.lines).join("\n") || text.slice(-2000), code !== 10);
}

let version;

async function main() {
    version = (await run(["cbmc", "--version"])).text.trim();
    await pool(library, async ([name, out]) => {
        const { code, text } = await run([...compile, "-c", join(here, `library/${name}.c`), "-o", out]);
        if (code) throw new Stop(text);
    });
    const paths = [".", "svg", "vp8", "complete"].flatMap(folder => readdirSync(join(native, folder)).filter(f => f.endsWith(".c")).sort().map(f => join(native, folder, f)));
    const [test, ...units] = await pool([join(here, "faults.c"), ...paths], path => new Unit(path).read()), all = new Map(), contained = new Set();
    // Nothing would be known about the functions of such a file.
    const wrong = units.filter(u => u.error).map(u => `${u.title}: ${u.error}`);
    if (wrong.length) throw new Stop(wrong.join("\n"));
    // Nobody would prove these, but other proofs would rely on them.
    const lost = units.flatMap(u => [...u.promises].filter(([, p]) => dirname(p.file) === here).map(([name]) => name));
    if (lost.length) throw new Stop(`Promises in this folder have no proof: ${[...new Set(lost)].join(", ")}`);
    // Each proof has the library next to it, and with that the promises of some headers. Another function with such a
    // name can't be linked, so the proofs of its whole file would fail.
    const common = (await pool([...library.keys()], name => new Unit(join(here, `library/${name}.c`)).read())).flatMap(u => [...u.promises]);
    const twice = units.flatMap(u => common.filter(([name, p]) => u.promises.has(name) && u.promises.get(name).id !== p.id)
        .map(([name, p]) => `${name}() has a promise in ${relative(native, u.promises.get(name).file)} and in ${relative(native, p.file)}. Give one of them another name.`));
    if (twice.length) throw new Stop([...new Set(twice)].join("\n"));
    for (const unit of units) {
        for (const [name, place] of unit.functions) {
            if (!unit.promises.has(name)) continue;
            if (!("trusted" in unit.options(name))) for (const f of unit.reached(name).contained) if (unit.functions.has(f)) contained.add(unit.functions.get(f).id);
            // A function of a header is proven once.
            const id = `${name} ${place.id}`;
            if (!all.has(id) || basename(unit.path, ".c") === basename(place.file).replace(/\.\w+$/, "")) all.set(id, { unit, name, place });
        }
    }
    // Several files can have a function with the same name.
    const jobs = [...all.values()].map(job => ({ ...job, title: [...all.values()].filter(j => j.name === job.name).length === 1 ? job.name : `${job.name} (${relative(native, job.place.file)})` }));
    const trusted = new Set(jobs.filter(j => "trusted" in j.unit.options(j.name)).map(j => j.title));
    if (options.missing) {
        const seen = new Set([...contained, ...jobs.map(j => j.place.id)]), promised = seen.size, lines = [];
        for (const unit of units) {
            const without = [...unit.functions].filter(([, place]) => !seen.has(place.id));
            for (const [, place] of without) seen.add(place.id);
            if (without.length) lines.push(`${unit.title}: ${without.map(([n]) => n).sort().join(" ")}`);
        }
        const differs = ({ unit, name }) => units.some(u => u.promises.get(name)?.id === unit.promises.get(name).id && u.needs.get(name) !== unit.needs.get(name));
        const hidden = jobs.filter(differs).map(j => j.title);
        const now = [...lines, `trusted: ${[...trusted].sort().join(" ")}`, `hidden: ${hidden.sort().join(" ")}`].join("\n") + "\n", before = existsSync(list) ? readFileSync(list, "utf8") : "";
        console.log(`${jobs.length} functions with a promise, ${contained.size} inside of them, ${seen.size - promised} without a proof, ${trusted.size} promises are trusted, ${hidden.length} need more in their own file`);
        if (options.write) return writeFileSync(list, now);
        if (now === before) return;
        const entries = text => new Set(text.split("\n").flatMap(l => { const [file, functions = ""] = l.split(": "); return functions.split(/ (?!\()/).filter(Boolean).map(f => `${file}: ${f}`); }));
        const [is, was] = [now, before].map(entries);
        throw new Stop(["unproven.txt isn't up to date (prove.mjs --missing --write).", ...[...is.difference(was)].map(x => `now without a proof: ${x}`), ...[...was.difference(is)].map(x => `no longer: ${x}`)].join("\n"));
    }
    let chosen = jobs.filter(j => !names.length && !options.file.length || names.includes(j.name) || options.file.includes(relative(native, j.place.file)));
    const unknown = names.filter(n => !chosen.some(j => j.name === n));
    if (unknown.length) throw new Stop(`No promise for ${unknown.join(", ")}`);
    const [part, parts] = options.shard.split("/").map(Number);
    chosen = chosen.filter(j => !trusted.has(j.title)).filter((_, i) => i % parts === part - 1);
    if (!chosen.length) throw new Stop("Nothing to prove");
    if (!options.trace) {
        const faults = [...test.functions.keys()].filter(n => test.promises.has(n) && !("trusted" in test.options(n)));
        if (test.error || !faults.length) throw new Stop(`faults.c: ${test.error ?? "nothing is there"}`);
        await pool(faults, async name => {
            const { good, broken, text } = await prove(test, name, name, 120);
            if (broken || good === name.startsWith("bad_")) throw new Stop(`The prover is wrong about ${name} in faults.c: ${text}`);
        });
    }
    const results = await pool(chosen, async ({ unit, name, title }) => {
        const { good, text, seconds } = await prove(unit, name, title);
        console.log(`${good ? "proven" : "FAILED"} ${title}: ${good ? "" : "\n"}${text} (${seconds.toFixed()} s)`);
        return good;
    });
    console.log(`${results.filter(Boolean).length} of ${chosen.length} functions proven`);
    if (!results.every(Boolean)) process.exitCode = 1;
}

try {
    await main();
} catch (error) {
    if (!(error instanceof Stop)) throw error;
    console.error(error.message);
    process.exit(1);
}
