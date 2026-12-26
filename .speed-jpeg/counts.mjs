import { readFileSync, writeFileSync } from "node:fs"; import { resolve } from "node:path";
const [out, width, group] = process.argv.slice(2), { pictures, folder } = await import(resolve("bench/pictures.mjs")), m = await import(resolve("build/" + (process.env.COUNTED ?? "counted") + "/node.mjs")); await m.warmUp?.();
const all = {}; for (const p of pictures.filter(p => p.group === group)) { const c = [0, 0, 0, 0, 0, 0]; let scale = -1; globalThis.lanesSeen = (s, ...v) => { scale = s; c[5]++; v.forEach((x, i) => c[i] += x >>> 0); }; await m.convert(readFileSync(folder + p.file), { format: "webp", quality: 80, width: +width }); all[p.id] = { scale, c }; }
writeFileSync(out, JSON.stringify(all)); process.exit(0);
