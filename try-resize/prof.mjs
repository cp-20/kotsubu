// GROUP=… node prof.mjs NAME...: time by function, with the loop of bench.mjs for each version alone
import { Session } from "node:inspector/promises"; import { spawnSync } from "node:child_process";
const names = process.argv.slice(2);
if (names.length > 1) { for (const n of names) spawnSync(process.execPath, ["--wasm-enforce-bounds-checks", import.meta.filename, n], { stdio: "inherit" }); process.exit(0); }
const s = new Session(); s.connect(); await s.post("Profiler.enable"); await s.post("Profiler.setSamplingInterval", { interval: 200 });
process.exit = () => {}; process.argv = [process.argv[0], "x", "/dev/null", names[0]]; process.env.MS ??= "15";
await s.post("Profiler.start"); const log = console.log; console.log = () => {}; await import("./bench.mjs"); console.log = log;
const { profile } = await s.post("Profiler.stop"), nodes = new Map(profile.nodes.map(x => [x.id, x.callFrame.url.startsWith("wasm") ? x.callFrame.functionName : ""])), sum = {};
profile.samples.forEach((x, k) => { const f = nodes.get(x); if (f) sum[f] = (sum[f] ?? 0) + profile.timeDeltas[k] / 1000; });
const runs = globalThis.runs + 1, all = Object.values(sum).reduce((a, b) => a + b, 0);
log(names[0].padEnd(6) + (1000 * all / runs).toFixed(0) + " µs: " +  Object.entries(sum).sort((a, b) => b[1] - a[1]).slice(0, 16).map(([f, t]) => `${f} ${(1000 * t / runs).toFixed(0)}`).join(", "));
process.kill(process.pid, "SIGKILL");
