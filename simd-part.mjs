// simd-part.mjs K/N: the names for prove.sh on this machine, one in each line. Only slow functions are divided. The
// times of the last complete run decide. Run it in the folder of the checkout, with that run's proven.json, if there is one.
import { existsSync, readFileSync } from "node:fs";
const [k, n] = process.argv[2].split("/").map(Number), file = process.argv[3];
const { PROOFS } = await import(`${process.cwd()}/native/test/formulas.mjs`);
const before = existsSync(file) ? JSON.parse(readFileSync(file)) : {}, functions = new Map(), units = [];
for (const { name, title } of PROOFS) functions.set(name, [...functions.get(name) ?? [], [title, (before[title]?.seconds ?? 20) + 0.2]]);
for (const [name, cases] of functions) {
    const seconds = cases.reduce((a, [, s]) => a + s, 0);
    if (seconds > 200) units.push(...cases);
    else units.push([name, seconds]);
}
const parts = Array.from({ length: n }, () => ({ seconds: 0, names: [] }));
for (const [name, seconds] of units.sort((a, b) => b[1] - a[1])) {
    const least = parts.reduce((a, b) => b.seconds < a.seconds ? b : a);
    least.names.push(name);
    least.seconds += seconds;
}
if (process.argv[4]) console.error(parts.map(p => `${p.names.length} names, ${p.seconds | 0} s`).join("; "));
console.log(parts[k - 1].names.join("\n"));
