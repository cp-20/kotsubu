// node frames.mjs WIDTH EVERY PACKAGE...: animations as PNG with several packages in turns. The first one is the reference.
import { readFileSync } from "node:fs"; import { resolve } from "node:path"; import { cpus } from "node:os";
const { pictures, folder } = await import(resolve("bench/pictures.mjs")), [width, every, ...packages] = process.argv.slice(2), engines = [];
for (const p of packages) { const m = await import(resolve(p, "node.mjs")); await m.warmUp?.(); engines.push(m.convert); }
const rows = [];
for (const p of pictures.filter(p => p.group === "recordings").filter((_, i) => i % every === 0)) try {
    const file = readFileSync(folder + p.file), best = engines.map(() => Infinity), size = [];
    for (let all = 0, n = 0; n < 3 || all < 800 && n < 30; n++) for (const e of engines.keys()) {
        const t = performance.now(), r = await engines[e](file, { format: "png", width: +width }), ms = performance.now() - t;
        size[e] = r.data.length; all += ms / engines.length; best[e] = Math.min(best[e], ms);
    }
    rows.push({ id: p.id, best, size });
} catch (e) { console.log(p.id, e.code ?? String(e)); }
const at = (list, f) => list.sort((a, b) => a - b)[Math.floor(f * (list.length - 1))], text = v => (v >= 0 ? "+" : "") + v.toFixed(1);
console.log(cpus()[0].model, width, "px,", rows.length, "animations");
for (const e of engines.keys()) {
    const time = rows.map(r => 100 * (r.best[e] / r.best[0] - 1)), bytes = rows.map(r => 100 * (r.size[e] / r.size[0] - 1)), sum = f => rows.reduce((s, r) => s + f(r), 0);
    console.log(packages[e], `time: sum ${sum(r => r.best[e]).toFixed(0)} ms ${text(100 * (sum(r => r.best[e]) / sum(r => r.best[0]) - 1))} %, median ${text(at(time, .5))} (${text(at(time, .1))}…${text(at(time, .9))});`,
        `bytes: sum ${text(100 * (sum(r => r.size[e]) / sum(r => r.size[0]) - 1))} %, median ${text(at(bytes, .5))} (${text(at(bytes, .1))}…${text(at(bytes, .9))})`);
}
for (const r of rows) console.log(r.id, r.size.join(" "), r.best.map(t => t.toFixed(1)).join(" "));
process.exit(0);
