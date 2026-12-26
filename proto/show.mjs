// show.mjs FILE...: times and bytes of time.mjs by group, against the first package
import { readFileSync } from "node:fs";
const files = process.argv.slice(2).map(f => JSON.parse(readFileSync(f))), { packs } = files[0], rows = files.flatMap(f => f.rows), good = rows.filter(r => !r.error);
console.log(`${rows.length} cases, ${rows.length - good.length} failed`);
const sum = (l, f) => l.reduce((s, r) => s + f(r), 0), pc = x => `${x >= 0 ? "+" : ""}${(100 * x).toFixed(1)} %`;
for (const key of new Set(good.map(r => `${r.width} px Q${r.quality} ${r.group}`))) {
    const l = good.filter(r => `${r.width} px Q${r.quality} ${r.group}` === key);
    console.log(`${key} (${l.length}): ${packs.map((p, e) => { const more = l.map(r => r.best[e] - r.best[0]).sort((a, b) => a - b), at = f => more[Math.floor(f * (more.length - 1))].toFixed(2);
        return e ? `${p} time ${pc(sum(l, r => r.best[e]) / sum(l, r => r.best[0]) - 1)} (median ${at(.5)}, 95 % ${at(.95)}, most ${at(1)} ms; over 5 ms: ${l.filter(r => r.best[e] > 5 && r.best[0] <= 5).length}), bytes ${pc(sum(l, r => r.sizes[e]) / sum(l, r => r.sizes[0]) - 1)}` : `${p} ${(sum(l, r => r.best[0]) / l.length).toFixed(2)} ms`; }).join("\n    ")}`);
}
