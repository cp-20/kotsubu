// The time of single pictures by function: node one.mjs PACKAGE SYMBOLS ID...
import { Session } from "node:inspector/promises"; import { readFileSync, existsSync } from "node:fs";
const [pack, symbols, ...ids] = process.argv.slice(2), folder = process.env.HOME + "/.local/share/kotsubu-bench/repo/bench/local/pictures/";
const { convert, warmUp } = await import(pack + "/node.mjs"), names = readFileSync(symbols, "utf8").trim().split("\n").map(l => l.replace(/^\d+:/, ""));
await warmUp(); const s = new Session(); s.connect(); await s.post("Profiler.enable"); await s.post("Profiler.setSamplingInterval", { interval: 100 });
for (const id of ids) {
    const data = readFileSync(folder + id + "." + ["jpg", "png", "webp", "gif", "svg"].find(e => existsSync(folder + id + "." + e))), run = () => convert(data, { format: "webp", quality: 80, width: 360 });
    let best = 1e9; for (let i = 0; i < 15; i++) { const t = performance.now(); await run(); best = Math.min(best, performance.now() - t); }
    const n = Math.ceil(300 / best); await s.post("Profiler.start"); for (let i = 0; i < n; i++) await run();
    const { profile } = await s.post("Profiler.stop"), nodes = new Map(profile.nodes.map(x => [x.id, x.callFrame.functionName || "(js)"])), sum = {};
    profile.samples.forEach((x, k) => { const f = nodes.get(x).replace(/^wasm-function\[(\d+)\]$/, (_, m) => names[m]); sum[f] = (sum[f] ?? 0) + profile.timeDeltas[k] / 1000 / n; });
    for (const f of ["post", "(program)", "(idle)"]) delete sum[f];
    console.log(`${id} ${best.toFixed(1)} ms, ${(data.length / 1e6).toFixed(2)} MB: ` + Object.entries(sum).sort((a, b) => b[1] - a[1]).slice(0, 9).map(([f, t]) => `${f} ${t.toFixed(1)}`).join(", "));
}
process.kill(process.pid, "SIGKILL");
