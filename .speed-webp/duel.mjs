// node duel.mjs ROUNDS BASE NAME...: the encoder's time against BASE, for qualities 80 and 90. Each round is a new process, and the modules take turns; there is a control with the same code as BASE.
import { spawnSync } from "node:child_process"; import { copyFileSync, readFileSync, writeFileSync } from "node:fs"; import { tmpdir } from "node:os";
const [rounds, ...given] = process.argv.slice(2), env = process.env, dir = import.meta.dirname, names = [given[0], "control", ...given.slice(1)];
if (env.CHILD) {
    const { list, module } = await import("./load.mjs"), all = []; for (const n of names) all.push(await module("u-" + n));
    for (let k = 0; k < 4; k++) for (const p of list) for (const x of all) x.encode(p);
    const rows = list.map(p => { const t = names.map(() => []); let bytes; for (let r = 0, spent = 0; r < 24 || spent < 14 * names.length; r++) all.forEach((_, j) => { const i = (j + r) % names.length, a = performance.now(); bytes = all[i].encode(p); const d = performance.now() - a; spent += d; t[i].push(d); });
        const sums = all.map(x => [x.encode(p), x.m._result()]); if (!env.FREE && sums.some(([n, s]) => env.SHORTER ? n > sums[0][0] || n < sums[0][0] - 27 : s !== sums[0][1])) throw new Error("other bytes: " + p.id + " " + sums.join(" "));
        return { group: p.group, id: p.id, bytes, ms: t.map(v => { v.sort((a, b) => a - b); const n = Math.ceil(v.length / 3); return v.slice(0, n).reduce((a, b) => a + b) / n; }) }; });
    writeFileSync(env.CHILD, JSON.stringify({ names, rows })); process.exit(0);
}
// V8 shares the code of equal modules: so each one gets a section of its own
copyFileSync(`${dir}/out/${names[0]}.wasm`, `${dir}/out/control.wasm`); copyFileSync(`${dir}/out/${names[0]}.mjs`, `${dir}/out/control.mjs`); writeFileSync(`${dir}/out/control.mjs`, readFileSync(`${dir}/out/control.mjs`, "utf8").replaceAll(names[0] + ".wasm", "control.wasm"));
for (const n of names) { const id = Buffer.from("u-" + n), body = Buffer.concat([Buffer.from([id.length]), id]); writeFileSync(`${dir}/out/u-${n}.wasm`, Buffer.concat([readFileSync(`${dir}/out/${n}.wasm`), Buffer.from([0, body.length]), body])); writeFileSync(`${dir}/out/u-${n}.mjs`, readFileSync(`${dir}/out/${n}.mjs`, "utf8").replaceAll(n + ".wasm", `u-${n}.wasm`)); }
const med = v => { v = [...v].sort((a, b) => a - b); return (v[v.length >> 1] + v[v.length - 1 >> 1]) / 2; }, pct = x => (100 * x - 100).toFixed(2).padStart(7);
for (const quality of [80, 90]) { const seen = new Map();
    for (let r = 0; r < +rounds; r++) {
        const f = `${tmpdir()}/duel-${quality}-${r}.json`, c = spawnSync("node", ["--wasm-enforce-bounds-checks", import.meta.filename, "1", ...given], { env: { ...env, CHILD: f, QUALITY: quality }, stdio: "inherit" }); if (c.status) process.exit(1);
        for (const row of JSON.parse(readFileSync(f)).rows) { const s = seen.get(row.id) ?? { ...row, ms: names.map(() => []) }; row.ms.forEach((x, i) => s.ms[i].push(x)); seen.set(row.id, s); } }
    const rows = [...seen.values()]; if (env.OUT) writeFileSync(`${env.OUT}/duel-${quality}.json`, JSON.stringify({ names, rows }));
    for (const g of new Set(rows.map(r => r.group))) { const some = rows.filter(r => r.group === g), both = r => r.ms[0].map((x, k) => Math.sqrt(x * r.ms[1][k])), sum = f => some.reduce((s, r) => s + med(f(r)), 0), base = sum(both);
        console.log(`Q${quality} ${g.padEnd(9)} ${(base / some.length).toFixed(4)} ms, ${Math.round(some.reduce((s, r) => s + r.bytes, 0) / some.length)} bytes; against base and control: ` + names.map((n, i) => `${n} ${pct(sum(r => r.ms[i]) / base)} % (${Array.from({ length: +rounds }, (_, k) => pct(some.reduce((s, r) => s + r.ms[i][k], 0) / some.reduce((s, r) => s + both(r)[k], 0)).trim()).join(" ")})`).slice(1).join(", ")); } }
