// Where the time goes, by function: node hot.mjs PACKAGE GROUP [EVERY]. Prints the group and some pictures of their own.
import { Session } from "node:inspector/promises"; import { readFileSync, readdirSync } from "node:fs"; import { resolve } from "node:path";
const [pack, group, every = 1] = process.argv.slice(2), { convert, warmUp } = await import(resolve(pack, "node.mjs")), { pictures, folder } = await import(resolve("bench/pictures.mjs"));
const names = readFileSync(pack + "/symbols", "utf8").trim().split("\n").map(l => l.replace(/^\d+:/, "")), all = group === "drawings-webp" ? readdirSync(folder + group).sort().map(f => ({ id: group + "/" + f.split(".")[0], file: group + "/" + f })) : pictures.filter(p => p.group === group), list = all.filter((p, i) => i % every === 0), files = list.map(p => readFileSync(folder + p.file));
await warmUp(); const s = new Session(); s.connect(); await s.post("Profiler.enable"); await s.post("Profiler.setSamplingInterval", { interval: 100 });
const options = { format: "webp", quality: 80, width: 360 }, total = {}, rows = [];
for (let i = 0; i < 6; i++) for (const f of files) await convert(f, options);
for (const [k, f] of files.entries()) {
    for (let i = 0; i < 3; i++) await convert(f, options);
    const n = 40; await s.post("Profiler.start"); for (let i = 0; i < n; i++) await convert(f, options);
    const { profile } = await s.post("Profiler.stop"), nodes = new Map(profile.nodes.map(n => [n.id, n.callFrame.functionName || "(js)"])), sum = {};
    profile.samples.forEach((id, j) => { const name = nodes.get(id).replace(/^wasm-function\[(\d+)\]$/, (_, n) => names[n]); if (!/^\((program|idle)\)$|^post$/.test(name)) sum[name] = (sum[name] ?? 0) + profile.timeDeltas[j] / 1000 / n; });
    rows.push({ id: list[k].id, w: list[k].width, h: list[k].height, sum, all: Object.values(sum).reduce((a, b) => a + b, 0) }); for (const [f, t] of Object.entries(sum)) total[f] = (total[f] ?? 0) + t;
}
const show = (name, sum, top) => { const all = Object.values(sum).reduce((a, b) => a + b, 0); console.log(`${name}: ${all.toFixed(2)} ms | ` + Object.entries(sum).sort((a, b) => b[1] - a[1]).slice(0, top).map(([f, t]) => `${f} ${(100 * t / all).toFixed(1)}`).join(" | ")); };
show("SUM", total, 40); rows.sort((a, b) => a.all - b.all);
for (const r of rows.filter((r, i) => /018|006/.test(r.id) || i === rows.length >> 1 || i >= rows.length - 3)) show(`${r.id} ${r.w}x${r.h}`, r.sum, 24);
(await import("node:fs")).writeFileSync(process.env.OUT + "/hot-" + group + ".json", JSON.stringify(rows)); process.exit(0);
