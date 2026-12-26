// node ops.mjs NAME: operations for each macroblock by function and group, and the least cycles for them on Zen 3 and 4:
// 6 operations, 4 with vectors (of them 2 multiplications, 2 that move bytes or shift), 2 loads and 1 store in a cycle
import { readFileSync, writeFileSync } from "node:fs"; import { list, groups, quality } from "./load.mjs";
const name = process.argv[2], pieces = JSON.parse(readFileSync(import.meta.dirname + `/out/${name}-pieces.json`)); let exports;
const old = WebAssembly.instantiate; WebAssembly.instantiate = async (...a) => { const r = await old(...a); exports = (r.instance ?? r).exports; return r; };
const m = await (await import(`./out/${name}-count.mjs`)).default(), result = {};
for (const g of groups) { const some = list.filter(p => p.group === g); let blocks = 0;
    for (let k = 0; k < pieces.length; k++) exports["_c" + k].value = 0n; // the first one also makes the tables
    if (g === groups[0]) { const p = some[0], a = m._malloc(p.data.length); m.HEAPU8.set(p.data, a); m._encode(a, p.w, p.h, quality, p.planes); m._free(a); for (let k = 0; k < pieces.length; k++) exports["_c" + k].value = 0n; }
    for (const p of some) { const a = m._malloc(p.data.length); m.HEAPU8.set(p.data, a); m._encode(a, p.w, p.h, quality, p.planes); m._free(a); blocks += p.blocks; }
    const by = {}; pieces.forEach((p, k) => { const n = Number(exports["_c" + k].value) / blocks; if (n) { const b = by[p.name] ??= {}; for (const [o, c] of Object.entries(p.ops)) b[o] = (b[o] ?? 0) + n * c; } });
    for (const b of Object.values(by)) { const v = o => b[o] ?? 0, vectors = v("mul") + v("shuffle") + v("vector"); b.all = vectors + v("load") + v("store") + v("scalar") + v("branch"); b.least = Math.max(b.all / 6, vectors / 4, v("mul") / 2, v("shuffle") / 2, v("load") / 2, v("store")); }
    result[g] = by; const sum = k => Object.values(by).reduce((s, b) => s + (b[k] ?? 0), 0);
    console.log(`${g}: ${sum("all").toFixed(0)} operations, least ${sum("least").toFixed(0)} cycles`); for (const [f, b] of Object.entries(by).sort((x, y) => y[1].all - x[1].all).slice(0, 26)) console.log(`  ${f.slice(1).padEnd(22)} ${b.all.toFixed(0).padStart(6)} least ${b.least.toFixed(0).padStart(5)}  ` + ["mul", "shuffle", "vector", "load", "store", "scalar", "branch"].map(o => `${o} ${(b[o] ?? 0).toFixed(0)}`).join(", ")); }
writeFileSync(import.meta.dirname + `/out/${name}-ops.json`, JSON.stringify(result));
