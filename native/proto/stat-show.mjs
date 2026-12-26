import { readFileSync } from "node:fs"; const rows = JSON.parse(readFileSync(process.argv[2])), q = process.env.Q.split(",");
for (const g of ["photos", "screens", "drawings"]) q.forEach((_, i) => { const t = new Array(64).fill(0); for (const r of rows.filter(r => r.group === g)) r.stats.s[i].forEach((x, k) => t[k] += x);
    const blocks = t.slice(48, 56).reduce((a, b) => a + b), line = (n, l) => console.log("  " + n.padEnd(34), l.map(x => String(x).padStart(7)).join(""));
    console.log(g, "Q" + q[i], blocks, "blocks; bins: distance or first cost in levels: <1/8 1/4 1/2 1 2 4 8 more");
    for (const n of [0, 1]) { line(`try ${n + 2}: share of blocks %`, t.slice(8 * n, 8 * n + 8).map(x => (100 * x / blocks).toFixed(1))); line("   wins %", t.slice(16 + 8 * n, 24 + 8 * n).map((x, k) => (100 * x / t[8 * n + k]).toFixed(0))); line("   gain per try, levels", t.slice(32 + 8 * n, 40 + 8 * n).map((x, k) => (x / 64 / t[8 * n + k]).toFixed(3))); }
    line("first cost: share %", t.slice(48, 56).map(x => (100 * x / blocks).toFixed(1))); line("   gain of both tries, levels", t.slice(56, 64).map((x, k) => (x / 64 / t[48 + k]).toFixed(3))); });
