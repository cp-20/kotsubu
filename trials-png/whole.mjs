// whole.mjs PACKAGE,PACKAGE... FILE...: whole conversions in turns. The first package counts as 100 %, and all have to give the same bytes.
import { readFileSync } from "node:fs"; import { resolve } from "node:path";
const [list, ...files] = process.argv.slice(2), names = list.split(","), packs = await Promise.all(names.map(n => import(resolve(n) + "/node.mjs")));
const options = JSON.parse(process.env.OPTIONS ?? `{"format":"webp","quality":80,"width":360}`), ms = +(process.env.MS ?? 60), rows = [];
for (const p of packs) await p.warmUp?.();
for (let i = 0; i < 4; i++) for (const f of files) { const d = readFileSync(f); for (const p of packs) await p.convert(d, options); }
await new Promise(done => setTimeout(done, 400));
for (const f of files) {
    const data = readFileSync(f), out = [], best = packs.map(() => 1e9);
    for (const p of packs) out.push(Buffer.from((await p.convert(data, options)).data));
    if (out.some(o => !o.equals(out[0]))) console.log("DIFFERENT", f);
    for (let start = performance.now(), i = 0; performance.now() - start < ms * packs.length || i < 3; i++) for (let k = 0; k < packs.length; k++) { const j = (k + i) % packs.length, t = performance.now(); await packs[j].convert(data, options); best[j] = Math.min(best[j], performance.now() - t); }
    rows.push({ f, best });
}
const median = a => a.sort((x, y) => x - y)[a.length >> 1], sum = k => rows.reduce((s, r) => s + r.best[k], 0);
console.log(`${process.env.TITLE ?? ""} (${files.length}):`, names.map((n, k) => `${n} ${(sum(k) / rows.length).toFixed(3)} ms` + (k ? ` ${((sum(k) / sum(0) - 1) * 100).toFixed(1)}% (median ${((median(rows.map(r => r.best[k] / r.best[0])) - 1) * 100).toFixed(1)}%)` : "")).join("  "));
const last = names.length - 1, by = rows.map(r => [r.best[last] / r.best[0] - 1, r]).sort((a, b) => a[0] - b[0]), text = ([d, r]) => `${r.f.split("/").pop()} ${r.best[0].toFixed(2)} ms ${(d * 100).toFixed(1)}%`;
console.log("  best:", by.slice(0, 5).map(text).join(", "), "\n  worst:", by.slice(-5).map(text).join(", "));
