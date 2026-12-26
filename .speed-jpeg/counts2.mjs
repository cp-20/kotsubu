import { readFileSync } from "node:fs"; import { resolve } from "node:path";
const { pictures, folder } = await import(resolve("bench/pictures.mjs")), m = await import(resolve("build/counted2/node.mjs")); await m.warmUp?.();
console.log("picture | MB | scale | blocks | rounds of values | behind table | slow | skip lookups | go back | full | behind (skip) | singles | behind (singles)");
for (const p of pictures.filter(p => p.group === "large" || p.group === "photos")) { const c = Array(12).fill(0); let scale = -1; globalThis.lanesSeen = (v, s) => { scale = s; v.forEach((x, i) => c[i] += x); };
    const d = readFileSync(folder + p.file); await m.convert(d, { format: "webp", quality: 80, width: 360 }); if (c[0] > 3000) console.log([p.id, (d.length / 1e6).toFixed(2), scale, c[0], ...[1, 2, 3, 4, 5, 6, 7, 8, 9].map(i => (c[i] / c[0]).toFixed(2))].join(" | ")); }
process.exit(0);
