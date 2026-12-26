import { readFileSync } from "node:fs";
export function show(names, rows, group) {
    const sum = names.map((_, e) => rows.reduce((s, r) => s + r.best[e], 0));
    console.log(`${group}: ${rows.length} pictures, different results: ${names.slice(1).map((n, e) => `${n} ${rows.filter(r => r.sums[e + 1] !== r.sums[0]).length}`).join(", ")}`);
    for (const [e, n] of names.entries()) { const ratio = rows.map(r => r.best[e] / r.best[0]).sort((a, b) => a - b), q = f => ((ratio[Math.floor(f * (ratio.length - 1))] - 1) * 100).toFixed(1);
        console.log(`  ${n.padEnd(12)} ${sum[e].toFixed(1).padStart(7)} ms ${((sum[e] / sum[0] - 1) * 100).toFixed(1).padStart(6)} % | each: 10th ${q(.1)}, median ${q(.5)}, 90th ${q(.9)}, worst ${q(1)}`); }
}
if (import.meta.main) { const [names, group, ...files] = process.argv.slice(2); show(names.split(","), files.flatMap(f => JSON.parse(readFileSync(f))), group); }
