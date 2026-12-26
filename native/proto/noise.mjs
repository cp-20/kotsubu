// node noise.mjs PACKAGE...: bytes and ms of the animation of noise in test/valid.test.mjs
import { resolve } from "node:path"; import { apng } from "../../test/inputs.mjs";
const width = +(process.env.W ?? 3080), frames = 1000; let seed = 1; const some = () => (seed = Math.imul(1664525, seed) + 1013904223 >>> 0) >>> 21;
const noise = Array.from({ length: 10 }, () => Buffer.from(Array.from({ length: width }, some).flatMap(x => [255 * (x & 1), 255 * (x >> 1 & 1), 255 * (x >> 2 & 1), x >> 3 || 1])));
const file = apng(width, 1, Array.from({ length: frames }, (_, i) => noise[i % 10]), Array(frames).fill([1, 10]), 0);
for (const p of process.argv.slice(2)) { const { convert } = await import(resolve(p, "node.mjs")); for (const quality of [80, 90, 99]) { const t = performance.now(), { data } = await convert(file, { quality }); console.log(p, "Q" + quality, data.length, "bytes", (data.length / 2 ** 23).toFixed(3), "of 8 MiB", (performance.now() - t).toFixed(0), "ms"); } }
