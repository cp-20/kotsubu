// Paired times of the public JPEG files. Each round is a process of its own, with the packages in another order.
//   GROUP=large,photos WIDTHS=360 EVERY=1 node duel.mjs OUT ROUNDS PACKAGE...
import { spawnSync } from "node:child_process"; import { readFileSync, writeFileSync } from "node:fs"; import { resolve } from "node:path";
const [out, rounds, ...packs] = process.argv.slice(2), env = process.env, every = +(env.EVERY ?? 1), groups = (env.GROUP ?? "large,photos").split(",");
if (env.CHILD) {
    const { pictures, folder } = await import(resolve("bench/pictures.mjs")), engines = [], rows = [];
    for (const p of packs) { const m = await import(resolve("build", p, "node.mjs")); await m.warmUp?.(); engines.push(m.convert); }
    const { readdirSync, existsSync } = await import("node:fs"), own = ["drawings-webp", "masks-webp", "animations-webp"].flatMap(d => existsSync(folder + d) ? readdirSync(folder + d).sort().map(f => ({ id: d + "/" + f.split(".")[0], group: d, file: d + "/" + f, width: 0, height: 0 })) : []);
    const list = [...pictures, ...own].filter(p => groups.includes(p.group)).filter((p, i) => i % every === (+(env.FROM ?? 0)) % every && (!env.IDS || env.IDS.split(",").includes(p.id)));
    for (const [k, p] of list.entries()) {
        const bytes = readFileSync(folder + p.file), best = engines.map(() => []), options = { format: "webp", quality: 80, width: +(env.WIDTH ?? 360) };
        // V8 needs some conversions for its best code. The first picture gets more of them.
        const skip = k ? 2 : 30; // At least seven that count, however slow the picture is
        for (let n = 0, spent = 0; n < skip + 7 || (n < skip + 40 && spent < 45 * engines.length); n++)
            for (const e of engines.keys()) { const t = performance.now(); await engines[e](bytes, options); const d = performance.now() - t; spent += d; if (n >= skip) best[e].push(d); }
        if (best.some(b => b.length < 7)) throw new Error(p.id + ": too few samples");
        // the mean of the fastest third
        rows.push({ id: p.id, group: p.group, w: p.width, h: p.height, ms: best.map(b => { b.sort((x, y) => x - y); const m = Math.max(1, Math.floor(b.length / 3)); return b.slice(0, m).reduce((x, y) => x + y, 0) / m; }) });
    }
    writeFileSync(out, JSON.stringify(rows)); process.exit(0);
}
const all = new Map(); let last = [];
for (let r = 0; r < +rounds; r++) {
    const order = packs.map((_, i) => i); if (r & 1) order.push(...last.splice(0).reverse()), order.splice(0, packs.length); else { for (let i = order.length - 1, x = 7919 * (r + 1) + 13; i > 0; i--) { x = x * 48271 % 2147483647; const j = x % (i + 1); [order[i], order[j]] = [order[j], order[i]]; } last = [...order]; }
    const f = `${out}.${r}`, { status } = spawnSync("node", ["--wasm-enforce-bounds-checks", import.meta.filename, f, "1", ...order.map(i => packs[i])], { env: { ...env, CHILD: 1 }, stdio: "inherit" });
    if (status) process.exit(status);
    for (const row of JSON.parse(readFileSync(f))) { const a = all.get(row.id) ?? { ...row, ms: packs.map(() => []) }; order.forEach((i, at) => a.ms[i].push(row.ms[at])); all.set(row.id, a); }
}
const rows = [...all.values()]; for (const r of rows) if (r.ms.some(v => v.length !== +rounds || v.some(x => !(x > 0.005)))) throw new Error(r.id + ": a time is missing");
const geo = v => Math.exp(v.reduce((s, x) => s + Math.log(x), 0) / v.length), sum = v => v.reduce((s, x) => s + x, 0);
writeFileSync(out, JSON.stringify({ packs, rows }));
const med = v => { v = [...v].sort((a, b) => a - b); return (v[v.length >> 1] + v[(v.length - 1) >> 1]) / 2; }, pct = x => (100 * x - 100).toFixed(2).padStart(7) + " %";
const kinds = groups.flatMap(g => g === "large" ? [["large", r => r.group === g], ["  ≥2880", r => r.group === g && r.w >= 2880], ["  1440–", r => r.group === g && r.w >= 1440 && r.w < 2880], ["  <1440", r => r.group === g && r.w < 1440]] : [[g, r => r.group === g]]);
for (const [name, is] of kinds) {
    const some = rows.filter(is); if (!some.length) continue;
    const base = some.map(r => geo(r.ms[0]));
    console.log(`${name.padEnd(8)} ${String(some.length).padStart(3)}  ${packs[0]}: median ${med(base).toFixed(2)} ms, sum ${sum(base).toFixed(1)}`);
    for (let i = 1; i < packs.length; i++) {
        const rel = some.map(r => geo(r.ms[i].map((x, k) => x / r.ms[0][k]))), s = [...rel].sort((a, b) => a - b), at = q => s[Math.min(s.length - 1, Math.floor(q * s.length))];
        console.log(`   ${packs[i].padEnd(14)} median ${pct(med(rel))}  sum ${pct(sum(some.map(r => geo(r.ms[i]))) / sum(base))}  p10 ${pct(at(.1))}  p90 ${pct(at(.9))}  by round ${Array.from({ length: +rounds }, (_, k) => pct(med(some.map(r => r.ms[i][k] / r.ms[0][k]))).trim()).join(" ")}  worst ${some.map((r, k) => [rel[k], r.id]).sort((a, b) => b[0] - a[0]).slice(0, 3).map(([x, id]) => id.replace(/.*\//, "") + pct(x)).join(",")}`);
    }
}
