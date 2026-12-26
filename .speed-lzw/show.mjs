// show.mjs FILE...: cycles for each code, all recordings together and the ten with the most codes. codes.json has the number of codes.
import { readFileSync } from "node:fs";
const codes = JSON.parse(readFileSync(new URL("codes.json", import.meta.url))), all = process.argv.slice(2).map(f => JSON.parse(readFileSync(f)));
const pc = x => ((x - 1) * 100).toFixed(2).padStart(7) + " %", add = v => v.reduce((a, b) => a + b, 0), med = v => [...v].sort((a, b) => a - b)[v.length >> 1];
for (const a of all) {
    const id = r => r.f.slice(0, 3), rows = a.rows.filter(r => codes[id(r)]), top = [...rows].sort((x, y) => codes[id(y)] - codes[id(x)]).slice(0, 10), n = add(rows.map(r => codes[id(r)]));
    console.log(`\n${a.cpu}, ${rows.length} recordings, clock ${(a.mhz / 1e3).toFixed(2)} GHz\n${"".padEnd(14)}   ms  cycles/code      sum   median   worst    ten largest: cycles for each code ${top.map(id).join(" ")}`);
    a.names.forEach((name, i) => console.log(name.padEnd(12), add(rows.map(r => r.t[i])).toFixed(1).padStart(7), (add(rows.map(r => r.t[i])) * a.mhz * 1e3 / n).toFixed(2).padStart(7), pc(add(rows.map(r => r.t[i])) / add(rows.map(r => r.t[0]))), pc(med(rows.map(r => r.t[i] / r.t[0]))), pc(Math.max(...rows.map(r => r.t[i] / r.t[0]))),
        "|", top.map(r => (r.t[i] * a.mhz * 1e3 / codes[id(r)]).toFixed(1).padStart(5)).join(""), "| other pixels:", rows.filter(r => !r.same[i]).length));
}
