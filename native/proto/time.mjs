// node time.mjs OUT MODULE...: ms of the encoder at Q80 for the pictures in the cache of tune.mjs (SHARD, WIDTH), in turns, the best of many rounds
import { readFileSync, readdirSync, writeFileSync } from "node:fs"; import { resolve } from "node:path"; import { cpus } from "node:os";
const [out, ...names] = process.argv.slice(2), width = process.env.WIDTH ?? 360, repo = resolve(import.meta.dirname, "../.."), cache = `${process.env.CACHE ?? resolve(repo, "../cache")}/${width}`, q = +(process.env.TIME_Q ?? 80); if (!(q >= 0 && q <= 100)) throw Error("TIME_Q is no quality");
const modules = []; for (const n of names) modules.push(await (await import(`${repo}/build/proto/${n}.mjs`)).default());
const load = (m, f) => { const { w, h } = JSON.parse(readFileSync(`${cache}/${f.slice(0, -4)}.json`)), rgb = readFileSync(`${cache}/${f}`), at = m._malloc(4 * w * h); for (let i = 0; i < w * h; i++) { for (let c = 0; c < 3; c++) m.HEAPU8[at + 4 * i + c] = rgb[3 * i + 2 - c]; m.HEAPU8[at + 4 * i + 3] = 255; } return { w, h, at, to: m._malloc(4 * w * h + 4096) }; };
const rows = [];
for (const f of readdirSync(cache).filter(f => f.endsWith(".raw"))) {
    const p = modules.map(m => load(m, f)), best = names.map(() => Infinity), bytes = [];
    for (let all = 0, still = 0; all < 1500 && (all < 60 || still < 12); still++)
        for (let k = 0; k < names.length; k++) { const j = (k + still) % names.length, t = performance.now(); bytes[j] = modules[j]._encode(p[j].at, p[j].w, p[j].h, q, p[j].to); const ms = performance.now() - t; all += ms / names.length; if (ms < best[j] * .995) still = 0; best[j] = Math.min(best[j], ms); }
    modules.forEach((m, i) => { m._free(p[i].at); m._free(p[i].to); }); rows.push({ group: f.split("-")[0], f, best, bytes });
}
writeFileSync(out, JSON.stringify({ cpu: cpus()[0].model, names, rows }));
