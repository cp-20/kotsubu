// Which changes repeat a proof, and which don't? prove.sh runs this. SLICES is a directory with the compiled subjects of the
// proofs in FEW.
import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { cpSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { availableParallelism, tmpdir } from "node:os";
import { join } from "node:path";
import { after, test } from "node:test";
import { pathToFileURL } from "node:url";
import { promisify } from "node:util";
import * as formulas from "./formulas.mjs";
import { Code, Formulas, moved } from "./slices.mjs";
import { Module } from "./symbolic.mjs";

const folder = mkdtempSync(join(tmpdir(), "slices-"));
after(() => rmSync(folder, { recursive: true }));
let files = 0;
/** What this text exports as a file somewhere else */
function loaded(text) {
    const file = join(folder, `${files++}.mjs`);
    writeFileSync(file, text);
    return import(pathToFileURL(file).href);
}

/* ---- A small example ---- */

const example = `
import { floorDiv as divided, squareRoot } from "./fraction.mjs";
import * as random from "./random.mjs";
export const PROOFS = [], RELIES = [];
export const casesOf = (subject, cases, f) => cases.map(values => ({ title: f.name + values, subject, f, values }));
function proof(subject, cases, f) { PROOFS.push(...casesOf(subject, cases, f)); }
/** A comment */
const helper = x => divided(x, 3n) + 1n;
const size = 2 * 4;
const table = [1, 2];
const list = new Map(), other = 5;
const later = [];
const early = [];
function fill(x) { list.set(x, 0); }
for (const x of [3, 4]) fill(x);
const squares = table.map(x => { later.push(x); return x * x; });
let state;
state = { deep: 5 };
class Plain { get() { return 6; } }
class Counting { static made = early.push(7); }
function
    onTwoLines() { return [squareRoot, random]; }
proof("A", [[1]], function* first(execute) { yield helper(BigInt(size)); });
proof("A", [[2]], function* second(execute) { yield [...list]; });
proof("A", [[3]], function* third(execute) { yield random.one.length; });
proof("A", [[4], [later.shift()]], function* fourth(execute) { yield later; });
proof("A", [[5]], function* fifth(execute) { yield [state, new Plain().get(), early]; });
PROOFS.push(...casesOf("A", [[6]], function* sixth(execute) { yield 9; }));
`;
const names = ["first", "second", "third", "fourth", "fifth", "sixth"];

/** The proofs that this change of the example repeats */
function repeated(from, to) {
    assert.equal(example.split(from).length, 2, from);
    const [before, now] = [example, example.replace(from, () => to)].map(text => new Formulas(text));
    return names.filter(name => before.proof(name).key !== now.proof(name).key).join(" ");
}

test("a proof depends on what its function uses", () => {
    assert.equal(repeated("yield helper(BigInt(size))", "yield helper(BigInt(size + 1))"), "first");
    assert.equal(repeated("+ 1n;", "+ 2n;"), "first");
    assert.equal(repeated("2 * 4", "2 * 5"), "first");
    assert.equal(repeated("floorDiv as divided", "squareRoot as divided"), "first");
    assert.equal(repeated("* as random", "{ one as random }"), "third");
    assert.equal(repeated("title: f.name + values", "title: values + f.name"), names.join(" "));
});

test("a proof depends on everything that changes its tables", () => {
    assert.equal(repeated("list.set(x, 0)", "list.set(x, 1)"), "second");
    assert.equal(repeated("fill(x);", "fill(x + 1);"), "second");
    assert.equal(repeated("[1, 2]", "[1, 3]"), "fourth");
    assert.equal(repeated("later.push(x)", "later.push(0)"), "fourth");
    assert.equal(repeated("[later.shift()]", "[later.pop()]"), "fourth");
    assert.equal(repeated("deep: 5", "deep: 6"), "fifth");
    assert.equal(repeated("return 6", "return 7"), "fifth");
    assert.equal(repeated("early.push(7)", "early.push(8)"), "fifth");
});

test("other changes repeat nothing", () => {
    assert.equal(repeated("/** A comment */", "/** Another comment\n * with two lines */"), "");
    assert.equal(repeated("    onTwoLines()", "onTwoLines()"), "");
    assert.equal(repeated("return [squareRoot, random]", "return [random, squareRoot]"), "");
    assert.equal(repeated("PROOFS.push(...casesOf(\"A\"", "proof(\"A\", [[7]], function* seventh(execute) { yield 0; });\nPROOFS.push(...casesOf(\"A\""), "");
});

test("what nobody can follow is refused", () => {
    for (const text of ["export { helper };", "export * from \"./fraction.mjs\";", "import whole from \"./fraction.mjs\";", "import \"./fraction.mjs\";",
        "import { readFileSync } from \"node:fs\";", "const time = Date.now();", "const more = process.env.MORE;", "const any = Math.random();", "const late = import(\"./fraction.mjs\");"]) {
        assert.throws(() => new Formulas(`${example}${text}\n`), /which slices\.mjs doesn't know/, text);
    }
    assert.throws(() => new Formulas(example).proof("seventh"), /no proof with the function seventh/);
    assert.throws(() => new Formulas(example).names(["helpers"]), /doesn't declare helpers/);
});

test("the file of a proof gives the same as the whole one, with the same lines", async () => {
    const whole = new Map((await loaded(moved(example, ""))).PROOFS.map(({ title, f }) => [title, f]));
    for (const name of names) {
        const { text } = new Formulas(example).proof(name), found = (await loaded(text)).PROOFS;
        assert(found.some(({ f }) => f.name === name));
        for (const { title, f } of found) assert.deepEqual([...f()], [...whole.get(title)()], title);
        const lineOf = text => text.split("\n").findIndex(line => line.includes(`function* ${name}(`));
        assert.equal(lineOf(text), lineOf(example));
    }
});

/* ---- formulas.mjs itself ---- */

test("each proof of formulas.mjs has the same cases in its file", async () => {
    const all = new Formulas(readFileSync(join(import.meta.dirname, "formulas.mjs"), "utf8")), what = ({ f, ...rest }) => rest;
    assert.deepEqual(new Set(all.functions), new Set(formulas.PROOFS.map(({ f }) => f.name)));
    for (const name of all.functions) {
        const { PROOFS } = await loaded(all.proof(name).text), own = list => list.filter(({ f }) => f.name === name).map(what);
        assert.deepEqual(own(PROOFS), own(formulas.PROOFS));
    }
});

test("the name of a proof has everything that its function gets", () => {
    const isPlain = x => x === undefined || ["number", "string", "boolean"].includes(typeof x)
        || Array.isArray(x) && x.every(isPlain) && Object.keys(x).length === x.length
        || x !== null && typeof x === "object" && Object.getPrototypeOf(x) === Object.prototype && Object.values(x).every(isPlain);
    for (const { title, values } of formulas.PROOFS) {
        assert(isPlain([...values]), title);
        assert.deepEqual(Object.keys(values).slice(values.length), values.part ? ["part"] : [], title);
    }
});

/* ---- The compiled code ---- */

test("a proof depends on the functions that it has looked at, and on all data", () => {
    const moduleOf = (first, other, data = "\\00") => new Module(`(module
 (type $0 (func (param i32) (result i32)))
 (data $.rodata (i32.const 1024) "${data}")
 (elem $0 (i32.const 1) $pointed)
 (func $first (type $0) (param $0 i32) (result i32) ${first})
 (func $other (type $0) (param $0 i32) (result i32) ${other})
)`);
    const key = (...parts) => new Code(moduleOf(...parts)).of(["$first"]), first = "(i32.add (local.get $0) (i32.const 1))", other = "(local.get $0)";
    assert.equal(key(first, other), key(first, "(i32.const 2)"));
    assert.notEqual(key(first, other), key("(i32.add (local.get $0) (i32.const 2))", other));
    assert.notEqual(key(first, other), key(first, other, "\\01"));
    assert.notEqual(new Code(moduleOf(first, other)).all, new Code(moduleOf(first, "(i32.const 2)")).all);
});

test("a name that no proof has is an error", async () => {
    const all = join(import.meta.dirname, "prove-all.mjs");
    await assert.rejects(promisify(execFile)(process.execPath, [all, "--subjects", "resize_half", "resize_none"]), /There is no proof resize_none\./);
});

/** Run prove-all.mjs for the few proofs, in a copy of this directory where some files are different. The compiled code can be
 * different, too. Returns what it printed, and 1 as the status if a proof was refused or something else went wrong. */
async function run(options, changes = {}, code = {}) {
    const root = mkdtempSync(join(folder, "copy-")), native = join(import.meta.dirname, ".."), compiled = join(root, "compiled");
    const changed = (text, [from, to]) => {
        assert(text.search(from) >= 0, `${from}`);
        return text.replace(from, to);
    };
    mkdirSync(join(root, "native/test"), { recursive: true });
    symlinkSync(join(native, "../node_modules"), join(root, "node_modules"));
    for (const name of readdirSync(native)) if (name !== "test") symlinkSync(join(native, name), join(root, "native", name));
    // A link would lead a module back to this directory.
    for (const name of readdirSync(import.meta.dirname)) {
        const from = join(import.meta.dirname, name), to = join(root, "native/test", name);
        if (name.endsWith(".mjs")) writeFileSync(to, changes[name] ? changed(readFileSync(from, "utf8"), changes[name]) : readFileSync(from));
        else symlinkSync(from, to);
    }
    mkdirSync(compiled);
    for (const name of readdirSync(process.env.SLICES).filter(name => /\.(wat|map)$/.test(name))) {
        cpSync(join(process.env.SLICES, name), join(compiled, name));
        if (code[name]) writeFileSync(join(compiled, name), changed(readFileSync(join(compiled, name), "latin1"), code[name]), "latin1");
    }
    // An error has the output, too.
    const { stdout, stderr, code: status = 0 } = await promisify(execFile)(process.execPath, [join(root, "native/test/prove-all.mjs"), ...options, compiled, ...process.env.FEW.split(";")],
        { env: { ...process.env, PROVEN: join(folder, "proven.json") } }).catch(error => error);
    return { text: stdout + stderr, status, compiled };
}

/** What these functions return, with a few of them at the same time */
async function sideBySide(todo) {
    const results = [], left = [...todo.entries()];
    const work = async () => { for (let next; (next = left.shift());) results[next[0]] = await next[1](); };
    await Promise.all(Array.from({ length: availableParallelism() }, work));
    return results;
}

test("exactly those proofs run again that depend on a change", { skip: !process.env.SLICES && "it needs the compiled code" }, async () => {
    const few = process.env.FEW.split(";").sort(), { text, compiled } = await run([]);
    assert(!/REFUSED/.test(text) && /wrong functions and formulas are refused/.test(text), text);
    cpSync(join(compiled, "proven.json"), join(folder, "proven.json"));
    const [lossy, resize, half] = ["lossy_", "resize_", "resize_half"].map(start => few.filter(title => title.startsWith(start)));
    assert.deepEqual([lossy.length, resize.length, half.length], [2, 2, 1]);
    const again = (...changes) => async () => {
        const { text, status } = await run(["--repeats"], ...changes);
        assert.equal(status, 0, text);
        return text.split("\n").filter(line => few.includes(line)).sort();
    };
    const refused = (...changes) => async () => {
        const { text } = await run([], ...changes);
        return few.filter(title => text.includes(`${title}: `));
    };
    // One more line in a function that both proofs for lossy WebP files use. faults.mjs doesn't use it. Otherwise, nothing
    // would be proven at all if it's broken.
    const inHelper = line => ({ "formulas.mjs": [/^function surroundings\(.*\{$/m, `$&\n    ${line}`] });
    // One more instruction at the start of a compiled function, behind its variables
    const inHalf = instruction => ({ "RESIZE.wat": [/(\(func \$resize_half [^]*?\n)(  \((?!local |param|result|type|export))/, `$1  (${instruction})\n$2`] });
    const checks = [
        ["no change", again(), []],
        ["a comment in never.mjs", again({ "never.mjs": [/^export const NEVER = \[/m, "$&\n    // Another reason"] }), []],
        ["a line of symbolic.mjs", again({ "symbolic.mjs": [/^const STACK = 65536;/m, "const STACK = 65537;"] }), few],
        ["a line of z3.mjs", again({ "z3.mjs": [/^const load = /m, "\n$&"] }), few],
        ["a line of a formula", again(inHelper(";")), lossy],
        ["a formula that stops at once", refused(inHelper("throw new Error(\"planted\");")), lossy],
        ["a formula that breaks its thread", refused(inHelper("throw new WebAssembly.RuntimeError(\"planted\");")), lossy],
        ["an instruction", again({}, inHalf("nop")), half],
        ["an instruction that nobody knows", refused({}, inHalf("i32.unknown")), half],
        ["static data", again({}, { "RESIZE.wat": [/(\(data [^"]*")/, "$1\\01"] }), resize],
    ];
    const found = await sideBySide(checks.map(([, check]) => check));
    for (const [i, [name, , expected]] of checks.entries()) assert.deepEqual(found[i], expected, name);
});
