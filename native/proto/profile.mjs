// node profile.mjs MODULE...: ms at Q80 for each function and picture, by group (needs the cached pictures of tune.mjs and NAMES=1 build-real.sh)
import { readFileSync, readdirSync } from "node:fs"; import { Session } from "node:inspector/promises"; import { resolve } from "node:path";
const repo = resolve(import.meta.dirname, "../.."), cache = resolve(repo, "../cache/360"), rounds = +(process.env.ROUNDS ?? 12), session = new Session(); session.connect();
await session.post("Profiler.enable"); await session.post("Profiler.setSamplingInterval", { interval: 100 });
const files = readdirSync(cache).filter(f => f.endsWith(".raw")), total = {}, names = process.argv.slice(2), ms = {};
for (const name of names) {
    const m = await (await import(`${repo}/build/proto/${name}.mjs`)).default();
    for (const group of ["photos", "large", "screens", "drawings"]) {
        const some = files.filter(f => f.startsWith(group + "-")).slice(0, 8).map(f => { const { w, h } = JSON.parse(readFileSync(`${cache}/${f.slice(0, -4)}.json`)), rgb = readFileSync(`${cache}/${f}`), at = m._malloc(4 * w * h); for (let i = 0; i < w * h; i++) { for (let c = 0; c < 3; c++) m.HEAPU8[at + 4 * i + c] = rgb[3 * i + 2 - c]; m.HEAPU8[at + 4 * i + 3] = 255; } return { w, h, at, to: m._malloc(4 * w * h + 4096) }; });
        for (let n = 0; n < rounds; n++) for (const p of some) m._encode(p.at, p.w, p.h, 80, p.to);
        await session.post("Profiler.start"); const t = performance.now();
        for (let n = 0; n < rounds * 3; n++) for (const p of some) m._encode(p.at, p.w, p.h, 80, p.to);
        const all = (performance.now() - t) / rounds / 3 / some.length, { profile } = await session.post("Profiler.stop"), by = {}; let samples = 0;
        for (const node of profile.nodes) { by[node.callFrame.functionName] = (by[node.callFrame.functionName] ?? 0) + node.hitCount; samples += node.hitCount; }
        (ms[group] ??= {})[name] = all;
        for (const [f, n] of Object.entries(by)) ((total[group] ??= {})[f] ??= {})[name] = n / samples * all;
    }
}
for (const g in total) { console.log(g.padEnd(24), names.map(n => ms[g][n].toFixed(3).padStart(8)).join(" ")); for (const [f, v] of Object.entries(total[g]).sort((a, b) => Math.max(...Object.values(b[1])) - Math.max(...Object.values(a[1]))).slice(0, 14)) console.log("  " + f.slice(0, 22).padEnd(22), names.map(n => (v[n] ?? 0).toFixed(3).padStart(8)).join(" ")); }
process.exit(0);
