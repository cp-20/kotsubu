// node times.mjs NAMES FILE...: bytes and time of each configuration against the first one, by group (the second one is the control)
import { readFileSync } from "node:fs";
const names = process.argv[2].split(","), rows = process.argv.slice(3).flatMap(f => readFileSync(f, "utf8").trim().split("\n")).map(l => l.split("\t")), sum = l => l.reduce((a, b) => a + b, 0), pc = v => ((v > 0 ? "+" : "") + v.toFixed(1)).padStart(5);
const q = (l, f) => l.toSorted((a, b) => a - b)[Math.min(l.length - 1, Math.floor(f * l.length))];
for (const r of rows) if (r[3] !== "right") console.log("WRONG", r[0]);
for (const g of new Set(rows.map(r => r[0].split("/")[0]))) { const some = rows.filter(r => r[0].startsWith(g + "/")), at = (r, i, k) => +r[5 + 2 * i + k];
    for (const [i, n] of names.entries()) { const b = sum(some.map(r => at(r, i, 0))), t = sum(some.map(r => at(r, i, 1))), d = some.map(r => 100 * (at(r, i, 0) / at(r, 0, 0) - 1)); console.log(g.padEnd(12), String(some.length).padStart(3), n.padEnd(12), "bytes", pc(100 * (b / sum(some.map(r => at(r, 0, 0))) - 1)), "median", pc(q(d, .5)), "p90", pc(q(d, .9)), "| ms", (t / some.length).toFixed(2).padStart(6), pc(100 * (t / sum(some.map(r => at(r, 0, 1))) - 1)), "% max", Math.max(...some.map(r => at(r, i, 1))).toFixed(2)); } }
