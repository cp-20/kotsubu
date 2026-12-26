// node again.mjs PICTURE PACKAGE...: the best and the median time of one picture in this process
import { readFileSync } from "node:fs"; import { resolve } from "node:path";
const [id, ...packs] = process.argv.slice(2), { pictures, folder } = await import("../bench/pictures.mjs"), p = pictures.find(p => p.id === id), bytes = readFileSync(folder + p.file), engines = [];
for (const x of packs) engines.push((await import(resolve(x, "node.mjs"))).convert);
const times = packs.map(() => []);
for (let i = 0; i < 60; i++) for (const e of engines.keys()) { const t = performance.now(); await engines[e](bytes, { format: "webp", quality: 80, width: 360 }); times[e].push(performance.now() - t); }
const out = {}; times.forEach((t, e) => { t.sort((a, b) => a - b); out[packs[e].replace(/.*\/|-package/g, "")] = `${t[0].toFixed(2)}/${t[30].toFixed(2)}`; });
console.log(id, ["old", "same", "new"].map(n => `${n} ${out[n]}`).join("  "), packs.map(p => p.replace(/.*\/|-package/g, "")).join(","));
process.exit(0);
