// node prof.mjs FILE.cpuprofile: self time by function
import { readFileSync, readdirSync } from "node:fs"; const dir = process.argv[2]; const p = JSON.parse(readFileSync(dir + "/" + readdirSync(dir).filter(f => f.endsWith(".cpuprofile")).at(-1)));
const name = new Map(p.nodes.map(n => [n.id, n.callFrame.functionName + (n.callFrame.url.startsWith("wasm") ? "" : " (js)")])), t = new Map(); p.samples.forEach((s, i) => t.set(name.get(s), (t.get(name.get(s)) ?? 0) + p.timeDeltas[i]));
const all = [...t.values()].reduce((a, b) => a + b); for (const [n, v] of [...t].sort((a, b) => b[1] - a[1]).slice(0, 22)) console.log((100 * v / all).toFixed(1).padStart(5), n);
