import { readFileSync, writeFileSync } from "node:fs";
const change = (f, ...list) => { let t = readFileSync(f, "utf8"); for (const [a, b] of list) { if (t.split(a).length !== 2) throw new Error(f + ": " + t.split(a).length + " " + a); t = t.replace(a, () => b); } writeFileSync(f, t); };
change("native/test/formulas.mjs", [`        yield [RGBA, 8, 1, filters, "two spans"];
    }`, `        yield [RGBA, 8, 1, filters, "two spans"];
    }
    yield* [0, 1].map(y => [RGB, 8, y, Array(4).fill(PAETH), "one span"]);
    yield [RGB, 8, 1, Array(4).fill(PAETH), "two spans"];`]);
