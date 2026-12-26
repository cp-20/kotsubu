// run.mjs STREAMS VARIANT... [MS=80] [EVERY=1] [ONLY=regex]: the time of each variant for each stream, in turns; the first one counts as 1.
import { readFileSync, readdirSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
const [folder, ...names] = process.argv.slice(2), ms = +(process.env.MS ?? 80), every = +(process.env.EVERY ?? 1), only = new RegExp(process.env.ONLY ?? "."), require = createRequire(import.meta.url);
const engines = await Promise.all(names.map(async n => require(`${process.cwd()}/build/inf/${n}.cjs`)()));
const files = readdirSync(folder).filter(f => f.endsWith(".z") && only.test(f)).sort().filter((_, i) => i % every === 0), rows = [];
for (const f of files) {
    const data = readFileSync(`${folder}/${f}`), at = engines.map(m => { const p = m._malloc(data.length + 64); m.HEAPU8.set(data, p); return p; }), checks = engines.map((m, i) => { const s = m._malloc(4), c = m._inflate_all(at[i], data.length, s) >>> 0, n = m.HEAPU32[s >> 2]; m._free(s); return `${c}/${n}`; });
    if (new Set(checks).size > 1) console.log(`DIFFERENT ${f}: ${checks.join(" ")}`);
    const best = names.map(() => 1e9);
    // Two rounds at least, and as many as fit in
    const start = performance.now();
    do engines.forEach((m, i) => { const t = performance.now(); m._inflate_all(at[i], data.length, 0); best[i] = Math.min(best[i], performance.now() - t); }); while (performance.now() - start < ms * names.length);
    engines.forEach((m, i) => m._free(at[i]));
    rows.push({ f, best, bytes: data.length, out: +checks[0].split("/")[1] });
}
writeFileSync(process.env.JSON_OUT ?? "build/inf/last.json", JSON.stringify({ names, rows }));
const median = a => a.sort((x, y) => x - y)[a.length >> 1], show = (title, list) => { if (list.length) console.log(title.padEnd(22) + names.map((_, i) => { const sum = list.reduce((s, r) => s + r.best[i], 0), first = list.reduce((s, r) => s + r.best[0], 0); return `${(sum / list.length).toFixed(3)} ms ${((sum / first - 1) * 100).toFixed(1)}% (median ${((median(list.map(r => r.best[i] / r.best[0])) - 1) * 100).toFixed(1)}%)`.padEnd(40); }).join("")); };
console.log("".padEnd(22) + names.map(n => n.padEnd(40)).join(""));
const screens = rows.filter(r => r.f[0] === "s"), photos = rows.filter(r => r.f[0] === "p");
show(`screens (${screens.length})`, screens); show("  slow (>= 3 ms)", screens.filter(r => r.best[0] >= 3)); show("  others", screens.filter(r => r.best[0] < 3)); show(`photos (${photos.length})`, photos); show("tiff photos", rows.filter(r => r.f.startsWith("tp"))); show("tiff screens", rows.filter(r => r.f.startsWith("ts")));
for (const r of rows.sort((a, b) => b.best[0] - a.best[0]).slice(0, +(process.env.TOP ?? 14))) console.log(r.f.padEnd(14), (r.bytes / 1e6).toFixed(2) + " MB", (r.out / 1e6).toFixed(1) + " MB", ...r.best.map((b, i) => `${b.toFixed(2)}${i ? ` (${((b / r.best[0] - 1) * 100).toFixed(1)}%)` : ""}`));
