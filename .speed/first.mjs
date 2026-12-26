// The first conversion of a new instance, each in its own process: node first.mjs ROUNDS IDS PACKAGE...
import { spawnSync } from "node:child_process"; import { readFileSync } from "node:fs"; import { resolve } from "node:path";
const [rounds, ids, ...packs] = process.argv.slice(2);
if (process.env.CHILD) {
    const { pictures, folder } = await import(resolve("bench/pictures.mjs")), m = await import(resolve("build", packs[0], "node.mjs"));
    const f = readFileSync(folder + pictures.find(p => p.id === "screens-webp/" + ids).file); await m.warmUp?.();
    const t = performance.now(), before = process.memoryUsage().rss; await m.convert(f, { format: "webp", quality: 80, width: 360 }); console.log(performance.now() - t, (process.memoryUsage().rss - before) / 1e6); process.exit(0);
}
const med = v => { v = [...v].sort((a, b) => a - b); return v[v.length >> 1]; }, all = packs.map(() => []);
for (const id of ids.split(",")) {
    const ms = packs.map(() => []), mb = packs.map(() => []);
    for (let r = 0; r < +rounds; r++) for (let k = 0; k < packs.length; k++) { const i = (k * (r & 1 ? packs.length - 1 : 1) + r) % packs.length; const o = spawnSync("node", ["--wasm-enforce-bounds-checks", import.meta.filename, "1", id, packs[i]], { env: { ...process.env, CHILD: 1 } }).stdout.toString().split(" ").map(Number); ms[i].push(o[0]); mb[i].push(o[1]); }
    if (ms.some(v => v.length !== +rounds || v.some(x => !(x > 0)))) throw new Error("a time is missing");
    ms.forEach((v, i) => all[i].push(med(v) / med(ms[0]))); console.log(id, packs.map((p, i) => `${p} ${med(ms[i]).toFixed(2)} ms ${med(mb[i]).toFixed(1)} MB`).join(" | "));
}
console.log("all", packs.map((p, i) => `${p} ${(100 * Math.exp(all[i].reduce((s, x) => s + Math.log(x), 0) / all[i].length) - 100).toFixed(1)} %`).join(" | "));
