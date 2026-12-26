// loop.mjs VARIANT STREAM TIMES: for perf stat
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
const [v, f, n] = process.argv.slice(2), m = await createRequire(import.meta.url)(`${process.cwd()}/build/inf/${v}.cjs`)();
const data = readFileSync(`../streams/${f}`), p = m._malloc(data.length + 64);
m.HEAPU8.set(data, p);
for (let i = 0; i < n; i++) m._inflate_all(p, data.length, 0);
