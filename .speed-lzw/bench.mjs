// Several versions of the LZW reader in turns: bench.mjs DIR FOLDER OUT NAME... The first one is the old one.
import { readFileSync, readdirSync, writeFileSync } from "node:fs"; import { cpus } from "node:os";
const [dir, folder, out, ...names] = process.argv.slice(2), rounds = +(process.env.ROUNDS ?? 12);
const mods = await Promise.all(names.map(async n => { const m = await (await import(`${dir}/${n}.mjs`)).default(); m._start(); return { m, src: m._malloc(40 << 20), list: m._malloc(12 * 20000) }; }));
export function images(g) { // where the codes of each image start, their bits and the pixels
    let p = 13 + (g[10] & 128 ? 3 << (g[10] & 7) + 1 : 0); const v = [];
    while (p < g.length && g[p] !== 0x3b) {
        if (g[p] === 0x21) { p += 2; while (g[p]) p += g[p] + 1; p++; continue; }
        if (g[p] !== 0x2c) break;
        const w = g.readUInt16LE(p + 5), h = g.readUInt16LE(p + 7), f = g[p + 9]; p += 10 + (f & 128 ? 3 << (f & 7) + 1 : 0);
        v.push([p + 1, g[p], w * h]); p++; while (g[p]) p += g[p] + 1; p++;
    }
    return v;
}
const rows = []; let seed = 1; const random = n => (seed = Math.imul(seed, 1103515245) + 12345 >>> 0, (seed >>> 8) % n);
const shuffled = n => { const v = [...Array(n).keys()]; for (let i = n - 1; i; i--) { const j = random(i + 1); [v[i], v[j]] = [v[j], v[i]]; } return v; };
const files = readdirSync(folder).filter(f => f.endsWith(".gif")).sort(); let cold = true;
if (process.env.ONLY) files.splice(0, 999, ...files.filter(f => process.env.ONLY.split(",").some(o => f.includes(o))));
for (const f of files) {
    const b = readFileSync(`${folder}/${f}`), v = images(b).filter(x => x[2] < 50e6 && x[1] >= 1 && x[1] <= 8).slice(0, 20000);
    if (!v.length || b.length > 40 << 20) continue;
    for (const e of mods) { e.m.HEAPU8.set(b, e.src); new Int32Array(e.m.HEAPU8.buffer, e.list, 3 * v.length).set(v.flat()); }
    const sums = mods.map(e => e.m._check(e.src, b.length, e.list, v.length) >>> 0), run = (e, n) => e.m._run(e.src, b.length, e.list, v.length, n);
    // V8 counts calls before it optimizes, so give it some time first.
    if (cold) for (const e of mods) for (let i = 0; i < 6; i++) { const t = performance.now(); while (performance.now() - t < 60) run(e, 1); await new Promise(r => setTimeout(r, 60)); }
    cold = false;
    const times = Math.max(1, Math.round(2 / run(mods[0], 1))), t = names.map(() => Infinity);
    for (let i = 0; i < rounds; i++) for (const n of shuffled(names.length)) t[n] = Math.min(t[n], run(mods[n], times) / times);
    rows.push({ f: f.replace(/\.gif$/, ""), images: v.length, t, same: sums.map(s => s === sums[0]) });
}
let mhz = 0; for (let i = 0; i < 9; i++) mhz = Math.max(mhz, mods[0].m._clock_speed(i));
writeFileSync(out, JSON.stringify({ cpu: cpus()[0].model, mhz, names, rows })); process.exit(0);
