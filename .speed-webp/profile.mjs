// node profile.mjs OUT NAME...: cycles for each macroblock by function and group. The clock is measured with a chain of steps that wait for each other.
import { Session } from "node:inspector/promises"; import { writeFileSync } from "node:fs"; import { cpus } from "node:os"; import { list, groups, module } from "./load.mjs";
const [out, ...names] = process.argv.slice(2), session = new Session(); session.connect(); await session.post("Profiler.enable"); await session.post("Profiler.setSamplingInterval", { interval: 50 });
const best = f => { let b = 1e9; for (let i = 0; i < 9; i++) { const t = performance.now(); f(); b = Math.min(b, performance.now() - t); } return b; };
const result = { cpu: cpus()[0].model, names, groups: {} }, ms = +(process.env.MS ?? 120);
const modules = []; for (const n of names) modules.push([n, await module(n)]);
for (const [, { encode }] of modules) for (let k = 0; k < 6; k++) for (const p of list) encode(p);
const ghz = () => 4 * 2e6 / best(() => modules[0][1].m._chain(3, 0x9e3779b1, 77, 2e6)) / 1e6; ghz();
for (const g of groups) for (const [name, { m, encode }] of modules) {
    const some = list.filter(p => p.group === g), by = {}, clock = ghz(); let total = 0, blocks = 0, per = 0;
    for (const p of some) {
        let fast = 1e9; for (let i = 0; i < 15; i++) { const t = performance.now(); encode(p); fast = Math.min(fast, performance.now() - t); }
        const n = Math.ceil(ms / fast), times = [];
        await session.post("Profiler.start"); for (let i = 0; i < n; i++) { const t = performance.now(); encode(p); times.push(performance.now() - t); }
        const { profile } = await session.post("Profiler.stop"), hit = {}; let all = 0;
        for (const x of profile.nodes) { const f = x.callFrame.functionName; if (f === "post" || f === "(program)" || f === "(idle)" || !x.hitCount) continue; hit[f] = (hit[f] ?? 0) + x.hitCount; all += x.hitCount; }
        // without the profiler, the mean of the fastest third
        const quiet = []; for (let i = 0; i < Math.max(20, n / 2); i++) { const t = performance.now(); encode(p); quiet.push(performance.now() - t); } quiet.sort((a, b) => a - b); const third = quiet.slice(0, Math.ceil(quiet.length / 3)), time = third.reduce((a, b) => a + b) / third.length;
        const cycles = time * clock * 1e6; total += cycles; blocks += p.blocks; per += time; for (const [f, h] of Object.entries(hit)) by[f] = (by[f] ?? 0) + cycles * h / all;
    }
    (result.groups[g] ??= {})[name] = { pictures: some.length, clock, ms: per / some.length, blocks, cycles: total / blocks, by: Object.fromEntries(Object.entries(by).map(([f, c]) => [f, c / blocks]).sort((a, b) => b[1] - a[1])) };
}
writeFileSync(out, JSON.stringify(result)); console.log(result.cpu);
for (const g of groups) for (const n of names) { const r = result.groups[g][n]; console.log(`${g} ${n}: ${r.pictures} pictures, ${r.clock.toFixed(2)} GHz, ${r.ms.toFixed(3)} ms, ${r.cycles.toFixed(0)} cycles per macroblock: ` + Object.entries(r.by).slice(0, 26).map(([f, c]) => `${f} ${c.toFixed(0)}`).join(", ")); }
process.exit(0);
