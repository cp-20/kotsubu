// The estimate for each piece in µs: node steps.mjs PACKAGE WIDTH ID...
import { readFileSync } from "node:fs"; import { resolve } from "node:path";
const [pack, widths, ...ids] = process.argv.slice(2), { pictures, folder } = await import(resolve("bench/pictures.mjs")), m = await import(resolve("build", pack, "node.mjs")); await m.warmUp?.();
const T = [[1500, 3000, 0, 26, 520], [1560, 3700, 0, 23, 640], [1950, 6200, 720, 39, 740], [2350, 3200, 330, 45, 530]];
for (const w of widths.split(",")) for (const p of pictures.filter(p => ids.includes(p.id))) { const out = []; let scale; globalThis.lanesSeen = (s, a, b, o, bits, n) => { const t = T[scale = s]; out.push(((a >>> 0) * t[0] + (b >>> 0) * t[1] + (o >>> 0) * t[2] - bits * t[3] - n * t[4]) / 64e3); };
    await m.convert(readFileSync(folder + p.file), { format: "webp", quality: 80, width: +w }); let sum = 0, worst = 0; for (const x of out) { sum = Math.max(0, sum + Math.min(x, 25)); worst = Math.max(worst, sum); }
    console.log(`${w} ${p.id} scale ${scale}: ${out.map(x => x.toFixed(0)).join(" ")} | all ${out.reduce((a, b) => a + b, 0).toFixed(0)} µs, highest sum ${worst.toFixed(0)}`); }
process.exit(0);
