// node times.mjs ROUNDS SIDE FILE...: the same as main.go in Node.js, with the same module
import { readFileSync } from "node:fs";
import { createAPI } from "../../../src/api.mjs";
import { instantiate } from "../../../src/engine/instance.mjs";

const [rounds, side, ...names] = process.argv.slice(2), files = names.map(name => new Uint8Array(readFileSync(name)));
let start = performance.now();
const module = await WebAssembly.compile(readFileSync(new URL("../../raster.wasm", import.meta.url)));
const { convert } = createAPI({ core: () => instantiate(module) }), options = { width: +side, height: +side, quality: 80 };
const compile = performance.now() - start;
start = performance.now();
await convert(files[0], options);
console.log(`compile ${compile.toFixed(0)} ms, first conversion ${(performance.now() - start).toFixed(1)} ms`);
const times = files.map(() => []), sizes = [];
for (let round = 0; round < rounds; round++) for (const [i, file] of files.entries()) {
    const start = performance.now(), { data } = await convert(file, options);
    times[i].push(performance.now() - start);
    sizes[i] = data.length;
}
for (const [i, all] of times.entries()) {
    const last = all.slice(Math.floor(all.length / 3)).sort((a, b) => a - b);
    console.log(`${last[last.length >> 1].toFixed(2)} ms\t${sizes[i]} bytes\t${names[i]}`);
}
