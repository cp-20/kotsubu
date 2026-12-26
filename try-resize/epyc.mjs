// node epyc.mjs FOLDER "GROUP=NAME,…": each machine by itself, and the mean of all. 0 % is the mean of base and its copy.
import { existsSync, readFileSync, readdirSync } from "node:fs";
const [d, list] = process.argv.slice(2), parts = readdirSync(d).filter(x => x.startsWith("out-")), cpu = p => /Model name:\s*(.*)/.exec(readFileSync(`${d}/${p}/log.txt`, "utf8"))?.[1].replace(/ \d+-Core.*/, "") ?? "?";
console.log(parts.map(p => cpu(p)).sort().join(", "));
for (const g of list.split(" ")) { const [group, names] = g.split("="), all = ["base", "same", ...names.split(",")], runs = parts.filter(p => existsSync(`${d}/${p}/${group}.json`)).map(p => ({ cpu: cpu(p), rows: JSON.parse(readFileSync(`${d}/${p}/${group}.json`)) }));
    if (!runs.length) { console.log(group, "was measured by no machine"); continue; }
    const old = r => (r.best[0] + r.best[1]) / 2, per = runs[0].rows.map((r, i) => ({ id: r.id, size: `${r.w}x${r.h}`, ms: runs.reduce((s, m) => s + old(m.rows[i]), 0) / runs.length, change: all.map((_, e) => runs.reduce((s, m) => s + m.rows[i].best[e] / old(m.rows[i]), 0) / runs.length - 1) }));
    console.log(`\n${group}: ${per.length} pictures, ${per.reduce((s, r) => s + r.ms, 0).toFixed(1)} ms, other bytes: ${all.map((n, e) => runs.some(m => m.rows.some(r => r.sums[e] !== r.sums[0])) ? n : "").filter(Boolean).join(" ") || "none"}`);
    for (const [e, n] of all.entries()) { const sum = m => 100 * (m.rows.reduce((s, r) => s + r.best[e], 0) / m.rows.reduce((s, r) => s + old(r), 0) - 1), q = per.map(r => 100 * r.change[e]).sort((a, b) => a - b), at = f => q[Math.floor(f * (q.length - 1))].toFixed(1);
        console.log(`  ${n.padEnd(6)} sum ${(runs.reduce((s, m) => s + sum(m), 0) / runs.length).toFixed(1).padStart(6)} % (${runs.map(m => m.cpu.slice(-4) + " " + sum(m).toFixed(1)).join(", ")}) | pictures: 10th ${at(.1)}, median ${at(.5)}, 90th ${at(.9)}, worst ${at(1)}`); }
    const last = all.length - 1; console.log("  slowest against before:", per.sort((a, b) => b.change[last] - a.change[last]).slice(0, 5).map(r => `${r.id.split("/")[1]} ${r.size} ${r.ms.toFixed(2)} ms ${(100 * r.change[last]).toFixed(0)} %`).join("; ")); }
