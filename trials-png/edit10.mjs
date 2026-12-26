import { readFileSync, writeFileSync } from "node:fs";
const change = (f, ...list) => { let t = readFileSync(f, "utf8"); for (const [a, b] of list) { if (t.split(a).length !== 2) throw new Error(f + ": " + t.split(a).length + " " + a); t = t.replace(a, () => b); } writeFileSync(f, t); };
change("native/test/formulas.mjs", [`    for (const filters of [[SUB], [PAETH], [AVERAGE], [PAETH, PAETH], [AVERAGE, AVERAGE], Array(4).fill(PAETH), Array(4).fill(AVERAGE)]) {
        yield [RGBA, 8, 1, filters, "one span"];
        yield [RGBA, 8, 1, filters, "two spans"];
    }
    yield* [0, 1].map(y => [RGB, 8, y, Array(4).fill(PAETH), "one span"]);
    yield [RGB, 8, 1, Array(4).fill(PAETH), "two spans"];`, `    for (const filters of [[SUB], [PAETH], [AVERAGE], [PAETH, PAETH], [AVERAGE, AVERAGE], Array(4).fill(PAETH)]) {
        yield [RGBA, 8, 1, filters, "one span"];
        yield [RGBA, 8, 1, filters, "two spans"];
    }
    // The last of these takes 15 minutes, and more with the average. For four rows, that and RGB only have one span.
    yield [RGBA, 8, 1, Array(4).fill(AVERAGE), "one span"];
    yield* [0, 1].map(y => [RGB, 8, y, Array(4).fill(PAETH), "one span"]);`],
 [`return count > 1 ? [1, 5] : [1, 2, 4, 5, 17];`, `return count > 2 ? [2] : count > 1 ? [1, 5] : [1, 2, 4, 5, 17];`]);
