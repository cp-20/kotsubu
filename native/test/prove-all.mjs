// Run all proofs of formulas.mjs, or only some.
//
//     prove-all.mjs DIRECTORY [NAME...]
//     prove-all.mjs --subjects [NAME...]             which subjects of kernels.c this needs
//     prove-all.mjs --ways DIRECTORY                 only whether all proofs together go everywhere
//     prove-all.mjs --sample DIRECTORY [NAME...]     no proofs, only random numbers: COUNT (4) for each way through each case,
//                                                    others for each SEED. With SHARD=1/3, a third of the cases
//     prove-all.mjs --repeats DIRECTORY [NAME...]    only which proofs this would run
//
// The directory has the compiled subjects, see prove.mjs. faults.mjs comes first: if somebody accepted what is wrong there,
// nothing here would be a proof.
//
// PROVEN is the name of a file with the results of earlier runs, and the new ones go to proven.json in the directory. A
// result still counts if all of this is the same:
//
// - The formulas. Each proof runs with a file that only has those which it uses, see slices.mjs.
// - The functions that it has looked at, and all static data of its subject
// - All files of our tools, Node.js and z3
//
// never.mjs and the C code that some formulas rely on are looked at in each run.
//
// Each case has LIMIT seconds (3600). With more, nobody has decided it, so it's refused, and the others go on.
//
// If UNTIL_REFUSED is a text, the run ends with the first refusal that has it. That is enough for a planted mistake, see planted.mjs.
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { join as path } from "node:path";
import { pathToFileURL } from "node:url";
import { FAULTS, UNSEEN } from "./faults.mjs";
import { PROOFS, RELIES } from "./formulas.mjs";
import { NEVER, TESTED } from "./never.mjs";
import { answers } from "./pool.mjs";
import { moduleOf, unseen, useDirectory } from "./prove.mjs";
import { Code, Formulas, filesOf, hash, importsOf, keyOf, moved } from "./slices.mjs";
import { VERSION } from "./z3.mjs";

const WORK = new URL("./prove.mjs", import.meta.url).href;
let directory;

/** A pattern where * is anything, and ? any character */
const patternOf = text => new RegExp(`^${text.replace(/[.+^${}()|[\]\\]/g, "\\$&").replaceAll("*", ".*").replaceAll("?", ".")}$`, "s");

/** What is wrong if not all proofs together go everywhere, or if never.mjs names other ways than those that are left */
function problemsOf(ways) {
    const open = [...unseen(ways)], named = new Set(), problems = [];
    // Each of the functions has to need it, not only one of them.
    for (const [names, pattern] of NEVER) {
        for (const name of names.split(" ")) {
            const found = open.filter(([other, way]) => other === name && patternOf(pattern).test(way));
            found.forEach(item => named.add(item));
            if (!found.length) problems.push(`never.mjs has ${pattern} for ${name}, but nothing like that is left.`);
        }
    }
    for (const [name, , patterns] of TESTED) {
        for (const [pattern, { length }] of Map.groupBy(patterns, x => x)) {
            const found = open.filter(([other, way]) => other === name && patternOf(pattern).test(way.replace(/\$\d+/g, "$")));
            found.forEach(item => named.add(item));
            if (found.length !== length) problems.push(`never.mjs has ${pattern} for ${name} ${length} times, but the code has it ${found.length} times.`);
        }
    }
    problems.push(...open.filter(item => !named.has(item)).map(([name, way]) => `${name}: no proof goes where this is ${way}`.slice(0, 300)));
    return problems;
}

function stop(reason) {
    console.error(reason);
    process.exit(1);
}

/** Everything in faults.mjs has to have the right answer. */
async function checkFaults(file) {
    const ways = [];
    for await (const [number, answer] of answers(WORK, FAULTS.map(({ title }) => ({ kind: "fault", file, title })), directory)) {
        const { reason, title } = FAULTS[number];
        if (reason === null ? answer.refused : !answer.refused?.includes(reason)) {
            stop(`faults.mjs says about ${title} "${reason ?? "this is right"}", but the answer was ${answer.refused ?? `${answer.results} results`}`);
        }
        ways.push(...answer.ways ?? []);
    }
    const names = new Set([...unseen(ways)].map(([name]) => name));
    if (!UNSEEN.every(name => names.has(name))) stop(`${UNSEEN} in faults.mjs has a way that no proof goes, and nobody has noticed it`);
    console.log(`${FAULTS.filter(({ reason }) => reason !== null).length} wrong functions and formulas are refused.`);
}

/** The code that some formulas rely on */
function checkSources() {
    const plain = text => text.replace(/\s+/g, "");
    for (const [name, file, text] of RELIES) {
        if (!plain(readFileSync(path(import.meta.dirname, "..", file), "utf8")).includes(plain(text))) stop(`${name} in formulas.mjs is only right if ${file} has this: ${text}`);
    }
}

/** What earlier runs have proven: for each proof, two hashes of what that depended on, its time, how many results it has, and
 * the ways and functions that it has seen */
class Proven {
    static FAULTS = "faults.mjs";
    #formulas = new Formulas(readFileSync(path(import.meta.dirname, "formulas.mjs"), "utf8"));
    #tools = hash([VERSION, createRequire(import.meta.url)("z3-solver/package.json").version, process.version,
        keyOf(filesOf(["prove-all.mjs", "replay.mjs"], ["formulas.mjs", "faults.mjs", "never.mjs"]))]);
    #slices = new Map();
    #codes = new Map();

    constructor(file) {
        this.entries = file && existsSync(file) ? JSON.parse(readFileSync(file)) : {};
        mkdirSync(`${directory}/formulas`, { recursive: true });
    }

    /** The file for some proofs, and a hash of what is in it. make() gives both. */
    #slice(name, make) {
        if (!this.#slices.has(name)) {
            const { text, key } = make(), file = `${directory}/formulas/${name}.mjs`;
            writeFileSync(file, text);
            this.#slices.set(name, { key, file: pathToFileURL(file).href });
        }
        return this.#slices.get(name);
    }

    #formulasOf({ f: { name } }) { return this.#slice(name, () => this.#formulas.proof(name)); }

    /** faults.mjs with the formulas that it imports */
    get #faults() {
        const text = readFileSync(path(import.meta.dirname, "faults.mjs"), "utf8"), { key, file } = this.#slice("of-faults", () => this.#formulas.names(importsOf(text)));
        return this.#slice("the-faults", () => ({ text: moved(text, file), key: hash([text, key]) }));
    }

    #code(subject) {
        if (!this.#codes.has(subject)) this.#codes.set(subject, new Code(moduleOf(subject)));
        return this.#codes.get(subject);
    }

    #key(proof) { return hash([this.#tools, proof.subject, proof.title, this.#formulasOf(proof).key]); }
    #keyOfFaults() { return hash([this.#tools, this.#faults.key, this.#code("FAULTS").all]); }

    /** Where the formulas of a proof are */
    file(proof) { return this.#formulasOf(proof).file; }

    /** The entry of a proof if nothing has changed since then that it depends on */
    get(proof) {
        const entry = this.entries[proof.title];
        return entry?.called && entry.key === this.#key(proof) && entry.code === this.#code(proof.subject).of(entry.called) ? entry : null;
    }

    add(proof, { seconds, results, ways, called }) {
        this.entries[proof.title] = { key: this.#key(proof), code: this.#code(proof.subject).of(called), seconds, results, ways, called };
    }

    /** Make sure that everything in faults.mjs has the right answer. */
    async checkFaults() {
        if (this.entries[Proven.FAULTS]?.key === this.#keyOfFaults()) return;
        await checkFaults(this.#faults.file);
        this.entries[Proven.FAULTS] = { key: this.#keyOfFaults() };
    }

    /** How long a proof took the last time */
    seconds(name) {
        return this.entries[name]?.seconds ?? Infinity;
    }

    write() {
        const names = new Set([Proven.FAULTS, ...PROOFS.map(({ title }) => title)]);
        writeFileSync(`${directory}/proven.json`, JSON.stringify(Object.fromEntries(Object.entries(this.entries).filter(([name]) => names.has(name)))));
    }
}

/** What these proofs answer, as jobs of this kind. One that breaks its thread is refused. That happens if z3 has no memory left, or needs too long. */
const answersOf = (kind, proofs, before, limit = 3600) => answers(WORK, proofs.map(proof => ({ kind, file: before.file(proof), title: proof.title })), directory,
    (number, error) => ({ refused: `${proofs[number].title}: this broke its thread: ${error.message}` }), Number(process.env.LIMIT ?? limit));

/** The ways that these proofs go, and why some of them are refused */
async function waysOfAll(proofs, before) {
    const ways = [], refused = [];
    for await (const [, answer] of answersOf("ways", proofs, before)) {
        if (answer.refused) refused.push(answer.refused);
        else ways.push(...answer.ways);
    }
    return { ways, refused };
}

/** Text for the end of prove.sh: how many there are, and each of them */
const listOf = (name, lines) => lines.length ? `${name}: ${lines.length}\n${lines.map(text => `${text.slice(0, 300)}\n`).join("")}` : "";

/** Results for random numbers instead of proofs. replay.mjs compares what goes to runs.json with the compiled functions. */
async function sampleAll(proofs, folder, before) {
    const runs = [], refused = [], late = [], [part, parts] = (process.env.SHARD ?? "1/1").split("/").map(Number), some = proofs.filter((_, i) => i % parts === part - 1);
    let results = 0, slowest = [0, ""];
    for await (const [i, answer] of answersOf("sample", some, before, 300)) {
        if (answer.refused) {
            (/it took more than \d+ s/.test(answer.refused) ? late : refused).push(answer.refused);
            continue;
        }
        if (process.env.TIMES) console.log(`${some[i].title}: ${answer.seconds.toFixed(1)} s, ${answer.results} results, ${answer.runs.length} runs`);
        runs.push(...answer.runs);
        results += answer.results;
        if (answer.seconds > slowest[0]) slowest = [answer.seconds, some[i].title];
    }
    writeFileSync(`${folder}/runs.json`, JSON.stringify(runs));
    console.log(`${listOf("WRONG cases", refused)}${listOf("NOT COMPARED, too slow", late)}${results} results of ${some.length} cases compared with formulas for random numbers, SEED=${process.env.SEED ?? 1}. The slowest: ${slowest[1]}, ${slowest[0].toFixed(0)} s`);
    process.exitCode = refused.length || late.length ? 1 : 0;
}

async function main([folder, ...names]) {
    const onlyWays = folder === "--ways", onlyNames = folder === "--repeats", onlySample = folder === "--sample";
    if (onlyWays || onlyNames || onlySample) folder = names.shift();
    for (const list of [PROOFS, FAULTS]) if (new Set(list.map(({ title }) => title)).size < list.length) stop("Two proofs have the same name.");
    const unknown = names.filter(x => !PROOFS.some(({ title, name }) => x === title || x === name));
    if (unknown.length) stop(`There is no proof ${unknown.join(", ")}.`);
    const proofs = PROOFS.filter(({ title, name }) => !names.length || names.includes(title) || names.includes(name));
    if (folder === "--subjects") return console.log([...new Set(proofs.map(({ subject }) => subject))].sort().join(" "));
    useDirectory(directory = folder);
    checkSources();
    if (onlySample) return sampleAll(proofs, folder, new Proven());
    const before = new Proven(process.env.PROVEN), ways = [], runs = [], totals = new Map(), todo = [];
    const refused = [], enough = process.env.UNTIL_REFUSED;
    for (const proof of proofs) {
        const found = before.get(proof);
        if (found) ways.push(...found.ways);
        else todo.push(proof);
    }
    if (onlyNames) return todo.forEach(({ title }) => console.log(title));
    console.log(`${proofs.length - todo.length} of ${proofs.length} cases are proven already for the same code and formulas.`);
    // Start with the slowest ones, so that no CPU has to wait for them at the end.
    todo.sort((a, b) => before.seconds(b.title) - before.seconds(a.title) || 0);
    for (const { name } of todo) totals.set(name, { left: (totals.get(name)?.left ?? 0) + 1, cases: 0, refused: 0, results: 0, seconds: 0 });
    if (onlyWays) {
        // Nobody knows which ways the refused cases go, so some of the others can belong to them.
        const { ways: more, refused } = await waysOfAll(todo, before), problems = problemsOf([...ways, ...more]);
        const text = `${listOf("REFUSED cases while looking for ways", refused)}${listOf("OPEN ways", problems)}`;
        writeFileSync(`${folder}/ways.txt`, text);
        console.log(text || "The proofs together go each way of the code.");
        if (text) console.log("More cases in formulas.mjs can go there, or never.mjs says why nothing does.");
        process.exitCode = text ? 1 : 0;
        return;
    }
    await before.checkFaults();
    for await (const [i, answer] of answersOf("proof", todo, before)) {
        const { name } = todo[i], total = totals.get(name);
        total.left--;
        total.cases++;
        if (answer.refused) {
            console.log(answer.refused);
            refused.push(answer.refused);
            total.refused++;
            if (enough && answer.refused.includes(enough)) break;
        } else {
            before.add(todo[i], answer);
            // With TIMES=1, it says how long each case takes.
            if (process.env.TIMES) console.log(`${todo[i].title}: ${answer.seconds.toFixed(0)} s`);
            total.results += answer.results;
            total.seconds += answer.seconds;
            runs.push(...answer.runs);
            ways.push(...answer.ways);
        }
        if (!total.left) console.log(total.refused ? `${name}: ${total.refused} of ${total.cases} cases REFUSED` : `${name}: ${total.cases} cases, ${total.results} results, ${total.seconds.toFixed(1)} s`);
    }
    before.write();
    writeFileSync(`${folder}/runs.json`, JSON.stringify(runs));
    // prove.sh repeats this at its end. Nobody knows which ways the refused cases go, so there is nothing to say about that.
    const problems = refused.length || names.length ? [] : problemsOf(ways);
    writeFileSync(`${folder}/refused.txt`, listOf("REFUSED cases", refused) + listOf("OPEN ways", problems));
    process.exitCode = refused.length || problems.length ? 1 : 0;
}

if (import.meta.main) await main(process.argv.slice(2));
