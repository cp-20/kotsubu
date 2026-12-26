// hot.mjs SYMBOLS FILE...: share of the functions in a whole conversion (WebP, 360 wide), for the sum of the files
import { Session } from "node:inspector/promises"; import { readFileSync } from "node:fs";
const [symbols, ...list] = process.argv.slice(2), { convert, warmUp } = await import(process.cwd() + "/" + (process.env.PACK ?? "dist") + "/node.mjs");
const names = readFileSync(symbols, "utf8").trim().split("\n").map(l => l.replace(/^\d+:/, "")), files = list.map(f => readFileSync(f));
await warmUp?.();
const go = async n => { for (let i = 0; i < n; i++) for (const f of files) await convert(f, { format: "webp", quality: 80, width: 360 }); };
await go(5); await new Promise(r => setTimeout(r, 300));
const s = new Session(); s.connect(); await s.post("Profiler.enable"); await s.post("Profiler.setSamplingInterval", { interval: 100 }); await s.post("Profiler.start");
const times = +(process.env.TIMES ?? 6); const t0 = performance.now(); await go(times); const all = (performance.now() - t0) / times / files.length;
const { profile } = await s.post("Profiler.stop"), nodes = new Map(profile.nodes.map(n => [n.id, n.callFrame.functionName])), sum = {};
profile.samples.forEach((id, k) => { const f = nodes.get(id).replace(/^wasm-function\[(\d+)\]$/, (_, n) => names[n]); sum[f] = (sum[f] ?? 0) + profile.timeDeltas[k] / 1000 / times / files.length; });
console.log(process.env.TITLE ?? "", files.length, "files,", all.toFixed(2), "ms each");
for (const [f, t] of Object.entries(sum).sort((a, b) => b[1] - a[1]).slice(0, +(process.env.TOP ?? 16))) console.log("  ", f.padEnd(28), t.toFixed(3), "ms", (t / all * 100).toFixed(1) + "%");
