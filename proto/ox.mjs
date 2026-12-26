// OUT_FILE=f SHARD=i/n node ox.mjs WIDTHS dist-old dist-new OXIPNG, or --sum FILE...: how much smaller is oxipng?
import { execFileSync } from "node:child_process"; import { existsSync, readFileSync, statSync, writeFileSync } from "node:fs"; import { resolve } from "node:path"; import { tmpdir } from "node:os";
let rows = [];
if (process.argv[2] === "--sum") rows = process.argv.slice(3).flatMap(f => JSON.parse(readFileSync(f)));
else {
    const { pictures, folder } = await import(resolve("bench/pictures.mjs")), [widths, before, after, ox] = process.argv.slice(2), engines = [];
    for (const p of [before, after]) engines.push((await import(resolve(p, "node.mjs"))).convert);
    const [part, parts] = process.env.SHARD.split("/").map(Number), tmp = `${tmpdir()}/ox${part}`, list = pictures.filter(p => ["photos", "large", "screens", "drawings"].includes(p.group) && existsSync(folder + p.file)).filter((_, i) => i % parts === part);
    for (const width of widths.split(",")) for (const p of list) try {
        const file = readFileSync(folder + p.file), size = [];
        for (const e of engines) { const r = await e(file, { format: "png", width: +width }); size.push(r.data.length); writeFileSync(tmp + ".png", r.data); }
        for (const level of ["2", "max"]) { execFileSync(ox, ["-o", level, "-t1", "-q", "--strip", "all", "--force", "--out", tmp + "o.png", tmp + ".png"]); size.push(statSync(tmp + "o.png").size); }
        rows.push({ id: p.id, group: p.group, width, size });
    } catch (e) { console.log(p.id, e.code ?? String(e)); }
    writeFileSync(process.env.OUT_FILE, JSON.stringify(rows));
}
const text = v => (v >= 0 ? "+" : "") + v.toFixed(1), at = (l, f) => l.sort((a, b) => a - b)[Math.floor(f * (l.length - 1))];
for (const w of new Set(rows.map(r => r.width))) for (const g of new Set(rows.map(r => r.group))) {
    const own = rows.filter(r => r.width === w && r.group === g), sum = i => own.reduce((s, r) => s + r.size[i], 0);
    console.log(`${w} px ${g} (${own.length}):`, [["new", 1], ["o2", 2], ["max", 3]].map(([n, i]) => `${n} ${text(100 * (sum(i) / sum(0) - 1))} sum ${text(at(own.map(r => 100 * (r.size[i] / r.size[0] - 1)), .5))} median`).join(" | "), "| against new:", [["o2", 2], ["max", 3]].map(([n, i]) => `${n} ${text(100 * (sum(i) / sum(1) - 1))} sum ${text(at(own.map(r => 100 * (r.size[i] / r.size[1] - 1)), .5))} median`).join(", "));
}
