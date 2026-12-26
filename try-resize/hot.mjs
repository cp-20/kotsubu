// Where the time of each public group goes, by function: node hot.mjs PACKAGE SYMBOLS [EVERY] [TOP] [GROUP]
import { Session } from "node:inspector/promises"; import { readFileSync } from "node:fs";
const [pack, symbols, every = 5, top = 14, only] = process.argv.slice(2), repo = process.cwd();
const { convert, warmUp } = await import(pack + "/node.mjs"), { pictures, folder } = await import(repo + "/bench/pictures.mjs");
const names = readFileSync(symbols, "utf8").trim().split("\n").map(l => l.replace(/^\d+:/, "")), groups = {};
await warmUp(); for (const [i, p] of pictures.entries()) if (!(i % every) && p.group !== "photos-avif" && (!only || p.group === only)) (groups[p.group] ??= []).push(readFileSync(folder + p.file));
const s = new Session(); s.connect(); await s.post("Profiler.enable"); await s.post("Profiler.setSamplingInterval", { interval: 100 });
for (const [g, files] of Object.entries(groups)) {
    const go = async n => { for (let i = 0; i < n; i++) for (const f of files) await convert(f, { format: "webp", quality: 80, width: 360 }).catch(() => {}); };
    await go(4); await new Promise(r => setTimeout(r, 200)); await s.post("Profiler.start"); await go(6);
    const { profile } = await s.post("Profiler.stop"), nodes = new Map(profile.nodes.map(n => [n.id, n.callFrame.functionName])), sum = {};
    profile.samples.forEach((id, k) => { const f = nodes.get(id).replace(/^wasm-function\[(\d+)\]$/, (_, n) => names[n]); sum[f] = (sum[f] ?? 0) + profile.timeDeltas[k] / 1000 / 6 / files.length; });
    for (const f of ["post", "(program)", "(idle)"]) delete sum[f];
    const all = Object.values(sum).reduce((a, b) => a + b, 0);
    console.log(g, all.toFixed(2) + " ms:", Object.entries(sum).sort((a, b) => b[1] - a[1]).slice(0, Number(top)).map(([f, t]) => `${f} ${(100 * t / all).toFixed(0)}%`).join(", "));
}
process.kill(process.pid, "SIGKILL");
