// OUT=file node whole.mjs WIDTHS PACKAGE...: whole conversions to PNG with several packages in turns, by group. The first one is the reference.
import { existsSync, readFileSync, writeFileSync } from "node:fs"; import { basename, resolve } from "node:path"; import { cpus } from "node:os";
const joined = process.argv[2] === "--sum" && process.argv.slice(3).map(f => JSON.parse(readFileSync(f))), rows = [];
const names = joined ? joined[0].names : process.argv.slice(3).map(p => basename(p).replace("dist-", ""));
if (joined) for (const j of joined) { console.log(j.cpu); rows.push(...j.rows); }
else {
    const { pictures, folder } = process.env.LIST ? { pictures: JSON.parse(readFileSync(process.env.LIST)).map(p => ({ ...p, group: p.id.split("/")[0], file: `${p.id}.${p.kind}` })), folder: process.env.FOLDER + "/" } : await import(resolve("bench/pictures.mjs")), engines = [], ids = (process.env.GROUPS ?? "photos,large,screens,screens-webp,drawings,recordings").split(","), [part, parts] = (process.env.SHARD ?? "0/1").split("/").map(Number);
    for (const p of process.argv.slice(3)) { const m = await import(resolve(p, "node.mjs")); await m.warmUp?.(); engines.push(m.convert); }
    const list = pictures.filter(p => ids.includes(p.group) && existsSync(folder + p.file)).filter((_, i) => i % parts === part);
    for (const width of process.argv[2].split(",")) for (const p of list) try {
        if (p.group === "recordings" && width !== "360") continue;
        const file = readFileSync(folder + p.file), best = engines.map(() => Infinity), size = [], options = { format: "png", width: +width };
        if (!rows.length) for (const end = performance.now() + 2000; performance.now() < end;) for (const e of engines) await e(file, options);
        for (let all = 0, still = 0, n = 0; n < 4 || still < 6 && all < +(process.env.MS ?? 60) && n < 60; n++, still++) for (const e of engines.keys()) {
            const t = performance.now(), r = await engines[e](file, options), ms = performance.now() - t;
            size[e] = r.data.length; all += ms / engines.length; if (ms < best[e] * .99) still = 0; best[e] = Math.min(best[e], ms);
        }
        rows.push({ id: p.id, group: p.group, width, best, size });
    } catch (e) { if (e.code !== "LIMIT_EXCEEDED") console.log(p.id, e.code ?? String(e)); }
    console.log(cpus()[0].model); writeFileSync(process.env.OUT_FILE, JSON.stringify({ cpu: cpus()[0].model, names, rows }));
}
const at = (list, f) => list.sort((a, b) => a - b)[Math.floor(f * (list.length - 1))], text = v => ((v >= 0 ? "+" : "") + v.toFixed(1)).padStart(6);
for (const width of new Set(rows.map(r => r.width))) for (const g of new Set(rows.map(r => r.group))) {
    const own = rows.filter(r => r.width === width && r.group === g), sum = f => own.reduce((s, r) => s + f(r), 0); if (!own.length) continue;
    console.log(`${width} px ${g}, ${own.length} files, ${(sum(r => r.best[0]) / own.length).toFixed(2)} ms`);
    for (const e of names.keys()) if (e) console.log(" ", names[e].padEnd(12), "time", text(100 * (sum(r => r.best[e]) / sum(r => r.best[0]) - 1)), "% sum,", text(at(own.map(r => 100 * (r.best[e] / r.best[0] - 1)), .5)), "median, most", text(Math.max(...own.map(r => r.best[e] - r.best[0]))), "ms, slowest", Math.max(...own.map(r => r.best[e])).toFixed(1),
        "| bytes", text(100 * (own.reduce((s, r) => s + Math.log(r.size[e] / r.size[0]), 0) / own.length)), "% mean,", text(100 * (sum(r => r.size[e]) / sum(r => r.size[0]) - 1)), "sum, worst", text(at(own.map(r => 100 * (r.size[e] / r.size[0] - 1)), 1)));
}
process.exit(0);
