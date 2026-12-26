// node decide.mjs FILE...: how good are rules for "no filter"? Columns: width id w h kind+1 rate none some, then pairs of trials
import { readFileSync } from "node:fs";
const rows = process.argv.slice(2).flatMap(f => readFileSync(f, "utf8").trim().split("\n").map(l => { const c = l.split("\t"), n = c.slice(4).map(Number); return { size: c[0], id: c[1], group: c[1].split("/")[0], w: +c[2], h: +c[3], kind: n[0] - 1, rate: n[1], none: n[2], some: n[3], t: { b4x8: [n[4], n[5]], b4x16: [n[6], n[7]], b4x32: [n[8], n[9]], b8x8: [n[10], n[11]], b8x16: [n[12], n[13]], b16x8: [n[14], n[15]], b1x32: [n[16], n[17]], b2x16: [n[18], n[19]] } }; }));
const show = (name, rule, area) => {
    const by = {}; let trials = 0, worst = 0, who = "", work = 0;
    for (const r of rows) { const [none, tried] = rule(r), own = none ? r.none : r.some, loss = own / Math.min(r.none, r.some) - 1, g = by[r.group] ??= [0, 0, 0]; g[0] += Math.log(own / r.some); g[1]++; g[2] += loss; trials += !!tried; work += tried ? Math.min(1, area / r.h) : 0; const bad = own / r.some - 1; if (bad > worst) { worst = bad; who = r.id + "@" + r.size; } }
    console.log(name.padEnd(24), Object.entries(by).map(([g, [s, n, l]]) => `${g} ${(100 * s / n).toFixed(2)} (loss ${(100 * l / n).toFixed(2)})`).join(" | "), `| tried ${(100 * trials / rows.length).toFixed(0)} %, work ${(100 * work / rows.length).toFixed(1)} %, worst +${(100 * worst).toFixed(1)} % ${who}`);
};
console.log(rows.length, "cases");
show("best", r => [r.none < r.some]); show("rate<1024", r => [r.rate < 1024]); show("rate<942", r => [r.rate < 942]);
for (const [t, area] of [["b4x8", 32], ["b4x16", 64], ["b8x8", 64], ["b4x32", 128], ["b8x16", 128], ["b16x8", 128]]) for (const [lo, hi] of [[942, 1045], [900, 1045], [800, 1045], [800, 1100], [600, 1100], [0, 1100], [0, 4096]]) for (const m of [1, 1.03]) show(`${t} ${lo}-${hi} ×${m}`, r => r.rate < lo ? [1] : r.rate >= hi ? [0] : [r.t[t][0] * m < r.t[t][1], 1], area);
