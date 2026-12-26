// The time of each public picture with several packages in turns, after V8 has optimized everything that this picture needs.
// GROUP=photos,large node --wasm-enforce-bounds-checks group.mjs OUT PACKAGE... [EVERY=n]
import { readFileSync, writeFileSync } from "node:fs";
import { resolve } from "node:path";
const [out, ...packs] = process.argv.slice(2), repo = process.cwd(), every = +(process.env.EVERY ?? 1);
const { pictures, folder } = await import(repo + "/bench/pictures.mjs"), engines = [];
for (const p of packs) { const m = await import(resolve(p, "node.mjs")); await m.warmUp?.(); engines.push(m.convert); }
const rows = [], options = { format: "webp", quality: 80, width: 360 };
for (const [i, p] of pictures.entries()) {
    if (i % every || p.group === "photos-avif" || process.env.GROUP && !process.env.GROUP.split(",").includes(p.group)) continue;
    const bytes = readFileSync(folder + p.file), best = engines.map(() => Infinity); const sizes = []; let error;
    const once = async e => { const t = performance.now(), r = await engines[e](bytes, options); sizes[e] = r.data.length; return performance.now() - t; };
    try {
        // Until the times don't get better any more for ten rounds, at least 80 ms and at most 1.2 s for each engine.
        for (let all = 0, still = 0; all < 1200 && (all < 80 || still < 10) || still < 3; still++)
            for (const e of engines.keys()) { const t = await once(e); all += t / engines.length; if (t < best[e] * .995) still = 0; best[e] = Math.min(best[e], t); }
    } catch (e) { error = e.code ?? String(e); }
    rows.push({ id: p.id, group: p.group, bytes: bytes.length, w: p.width, h: p.height, ms: error ? null : best[0], all: best, error, sizes });
}
writeFileSync(out, JSON.stringify(rows));
for (const group of new Set(rows.map(r => r.group))) for (const e of engines.keys()) {
    const some = rows.filter(r => r.group === group), ms = some.filter(r => !r.error).map(r => r.all[e]).sort((a, b) => a - b), q = f => ms[Math.min(ms.length - 1, Math.floor(f * ms.length))].toFixed(1);
    console.log(group.padEnd(13), `#${e}`, String(some.length).padStart(4), "failed", some.length - ms.length, "| p50", q(.5), "p75", q(.75), "p90", q(.9), "p95", q(.95), "max", q(1), "| sum", ms.reduce((s, v) => s + v, 0).toFixed(0), "kB", (some.reduce((s, r) => s + (r.error ? 0 : r.sizes[e]), 0) / 1000).toFixed(1), "| over 5 ms:", ms.filter(v => v > 5).length, "over 10:", ms.filter(v => v > 10).length);
}
process.exit(0);
