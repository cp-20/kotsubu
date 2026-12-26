// turns.mjs RAW ROUNDS SEED NAME=MODULE...: times in one process. Modules are loaded and run in random orders. Prints the mean of the best times for each group and name.
import { readFileSync } from "node:fs"; import { resolve } from "node:path"; import { cpus } from "node:os";
const [folder, rounds, seed, ...mods] = process.argv.slice(2); let s = +seed * 7919 + 13; const R = n => { s = s + 0x6d2b79f5 | 0; let t = Math.imul(s ^ s >>> 15, 1 | s); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) % n; }, mix = a => { for (let i = a.length - 1; i > 0; i--) { const j = R(i + 1); [a[i], a[j]] = [a[j], a[i]]; } return a; };
const m = []; for (const x of mix(mods)) { const [name, file] = x.split("="); m.push({ name, e: await (await import(resolve(file))).default() }); }
const list = readFileSync(folder + "/list.txt", "utf8").trim().split("\n").map(l => l.split(" ")), sum = {};
const keep = m.map(({ e }) => list.map(p => { const b = readFileSync(folder + "/" + p[0]), at = e._malloc(b.length); e.HEAPU8.set(b, at); return at; })), best = m.map(() => list.map(() => Infinity));
for (let k = 0; k < +rounds; k++) for (const i of mix(list.map((_, i) => i))) for (const j of mix(m.map((_, j) => j))) { const p = list[i], { e } = m[j]; e._size_of(keep[j][i], +p[2], +p[3], -2); const t = performance.now(); e._size_of(keep[j][i], +p[2], +p[3], -2); best[j][i] = Math.min(best[j][i], performance.now() - t); }
for (const [j, { name }] of m.entries()) list.forEach((p, i) => { const g = sum[p[1]] ??= {}; g[name] = (g[name] ?? 0) + best[j][i]; });
for (const [g, x] of Object.entries(sum)) console.log("TURN", cpus()[0].model.replace(/ /g, "_"), g, Object.entries(x).map(([n, t]) => n + "=" + (t / list.filter(p => p[1] === g).length).toFixed(4)).join(" "));
