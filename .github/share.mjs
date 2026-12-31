// Results of prove.mjs for everybody: what one of us has proven, nobody has to prove again. The key is prove.mjs's own one: a hash of the program that the
// solver gets, of its options, and of the versions of the tools. So a result only counts for exactly the same question.
//     PROOF_STORE=FILE [PROOF_STORE_NEW=FILE] NODE_OPTIONS="--import .../share.mjs" node native/proofs/memory/prove.mjs …
// Each line of the store is [key, seconds, GB, "proven" or "refused", text]. New lines go to PROOF_STORE_NEW, or to the store. prove.mjs --again doesn't ask it.
//
// PROOF_LIST=2/8 proves nothing: for the second of eight parts, it prints "open" and the name of each proof that has no result "proven" for the program that the code gives now. The program
// has the promises of all functions that it calls, so a changed promise also opens the proofs of all callers.
//
// The same for the proofs of functions with SIMD, native/test/prove-all.mjs. There, the key of a line is a hash of the two that prove-all.mjs has: one of the
// formulas and tools, and one of the compiled functions that the proof looked at. The text has both, and prove-all.mjs calculates them again for the code that
// it has. The results of a run count when replay.mjs has found the same ones in the engine, as in prove.sh.
import * as modules from "node:module";
import { createHash } from "node:crypto";
import { appendFileSync, existsSync, readFileSync } from "node:fs";

// The tests of prove.mjs ask the same questions several times, and want new answers.
const { PROOF_STORE, NODE_TEST_CONTEXT } = process.env, file = NODE_TEST_CONTEXT ? undefined : PROOF_STORE, { PROOF_STORE_NEW: news = file } = process.env, program = process.argv[1] ?? "";
const known = new Map();
function readStore() {
    for (const f of new Set([file, news])) {
        if (!existsSync(f)) continue;
        for (const line of readFileSync(f, "utf8").split("\n")) {
            if (!line) continue;
            // Somebody may be writing the last line right now.
            try { const entry = JSON.parse(line); known.set(entry[0], entry); } catch { /* not complete */ }
        }
    }
}

/** Load this program with these changes. If a part isn't there once, it stays as it is. */
function change(name, changes) {
    modules.registerHooks({
        load(url, context, next) {
            const loaded = next(url, context);
            if (!url.endsWith(name)) return loaded;
            let source = String(loaded.source);
            if (changes.some(([from]) => source.split(from).length !== 2)) {
                console.error(`share.mjs: this ${name.split("/").at(-1)} is another version, so its results aren't shared`);
                return loaded;
            }
            // Not with replace(): $ has a meaning there
            for (const [from, to] of changes) source = source.split(from).join(to);
            return { ...loaded, source };
        },
    });
}

if (file && program.endsWith("/native/proofs/memory/prove.mjs") && modules.registerHooks) {
    readStore();
    globalThis.proofStore = {
        get: key => known.get(key),
        put(...entry) {
            if (known.has(entry[0])) return;
            known.set(entry[0], entry);
            appendFileSync(news, JSON.stringify(entry) + "\n");
        },
    };
    change("/native/proofs/memory/prove.mjs", [
        ['    if (ask) return result(false, "");\n', `    const shared = !options.again && !options.trace && globalThis.proofStore.get(key);
    if (shared && (shared[3] === "proven" || options.results || unit.path === faults)) {
        if (!options.results) writeFileSync(kept, [key, shared[1] + " " + shared[2], shared[3], shared[4]].join("\\n"));
        return result(shared[3] === "proven", shared[4], { known: true, seconds: shared[1], peak: shared[2] });
    }
    if (ask) return result(false, "");
`],
        ["        const done = result(good, text);\n", `        const done = result(good, text);
        if (good || options.results || unit.path === faults) globalThis.proofStore.put(key, Number(done.seconds.toFixed(1)), Number(peak.toFixed(1)), good ? "proven" : "refused", text);
`],
        ["    if (parts > 1 && options.also.length) await", "    if (parts > 1) await"],
    ]);
    if (process.env.PROOF_LIST) change("/native/proofs/memory/prove.mjs", [["    const [part, parts] = options.shard", `    if (process.env.PROOF_LIST) {
        const open = [], [part, parts] = process.env.PROOF_LIST.split("/").map(Number);
        // Neighbours are in the same file, which each process has to read only once.
        chosen = chosen.filter((_, i) => Math.floor(i / 20) % parts === part - 1);
        await pool(chosen, async proof => { const { good, known } = await prove(proof, { ask: true }); if (!good || !known) open.push(proof.title); });
        for (const title of open.sort()) console.log("open " + title);
        console.log(open.length + " of " + chosen.length + " proofs are open");
        return;
    }
    const [part, parts] = options.shard`]]);
}

const simdKey = ({ key, code = "" }) => createHash("sha256").update("simd " + key + " " + code).digest("hex");

if (file && program.endsWith("/native/test/prove-all.mjs") && modules.registerHooks) {
    readStore();
    const found = new Map();
    for (const [, seconds, , answer, text] of known.values()) {
        if (answer !== "proven" || !text.startsWith('{"simd":')) continue;
        const { simd, ...entry } = JSON.parse(text);
        found.set(entry.key, [...found.get(entry.key) ?? [], { ...entry, seconds }]);
    }
    globalThis.simdStore = key => found.get(key) ?? [];
    change("/native/test/prove-all.mjs", [
        [`        const entry = this.entries[proof.title];
        return entry?.called && entry.key === this.#key(proof) && entry.code === this.#code(proof.subject).of(entry.called) ? entry : null;
`, `        const right = entry => entry?.called && entry.key === this.#key(proof) && entry.code === this.#code(proof.subject).of(entry.called), entry = this.entries[proof.title];
        if (right(entry)) return entry;
        const shared = globalThis.simdStore(this.#key(proof)).find(right);
        if (shared) this.entries[proof.title] = shared;
        return shared ?? null;
`],
        ["        if (this.entries[Proven.FAULTS]?.key === this.#keyOfFaults()) return;\n", `        if (!globalThis.simdStore(this.#keyOfFaults()).length && this.entries[Proven.FAULTS]?.key !== this.#keyOfFaults()) await checkFaults(this.#faults.file);
        this.entries[Proven.FAULTS] = { key: this.#keyOfFaults() };
        return;
`],
    ]);
}

if (file && program.endsWith("/native/test/replay.mjs")) process.on("exit", code => {
    const results = `${process.argv[2]}/proven.json`;
    if (code || !existsSync(results)) return;
    readStore();
    const lines = [];
    for (const [title, { seconds = 0, ...entry }] of Object.entries(JSON.parse(readFileSync(results, "utf8")))) {
        if (!known.has(simdKey(entry))) lines.push(JSON.stringify([simdKey(entry), Number(seconds.toFixed(1)), 0, "proven", JSON.stringify({ simd: title, ...entry })]) + "\n");
    }
    appendFileSync(news, lines.join(""));
});
