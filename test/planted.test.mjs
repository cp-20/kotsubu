// The lists of mistakes that we plant to see whether our tests and proofs find them. Planting takes hours, so it isn't done for each change. But a mistake
// whose code has changed can't be planted any more, and that would only be seen much later.
import assert from "node:assert/strict";
import { globSync, readFileSync } from "node:fs";
import { basename, join, resolve } from "node:path";
import test from "node:test";
import mistakes from "./properties/mistakes.mjs";
import past from "./properties/past.mjs";
import states from "./properties/states-mistakes.mjs";

const native = resolve(import.meta.dirname, "../native"), files = new Map();
const count = (file, text) => { if (!files.has(file)) files.set(file, readFileSync(join(native, file), "utf8")); return files.get(file).split(text).length - 1; };
const lists = { mistakes, past };
for (const file of globSync(join(native, "proofs/memory/planted/*.mjs")).filter(file => !file.endsWith("reasons.mjs"))) lists[basename(file, ".mjs")] = (await import(file)).default;

test("each mistake that we plant still has its place in the code", () => {
    const gone = Object.entries(lists).flatMap(([name, list]) => list.flatMap(([what, file, , from, , ...others]) =>
        [[file, from], ...others.filter(Array.isArray)].filter(([file, from]) => !count(file, from)).map(([file, from]) => `${name}.mjs: ${what}, in ${file}: ${from}`)));
    // states-planted.mjs takes only places that are there once.
    for (const [what, , , file, from] of states) if (count(file, from) !== 1) gone.push(`states-mistakes.mjs: ${what}, in ${file}: ${from}`);
    assert.deepEqual(gone, [], "Change these lists to the code of today, so that the same mistakes can be planted again");
    assert(Object.values(lists).flat().length + states.length > 1000);
});
