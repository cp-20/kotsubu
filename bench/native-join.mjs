// node bench/native-join.mjs [--cpu=NAME] [--partial] [OUT.json FOLDER...]: one file from the parts that native.mjs has written
//
// Several parts can have the same pictures. Then the times from the CPU of --cpu (9V74) count. Times are in ms and sizes in bytes.
import assert from "node:assert/strict";
import { readFileSync, readdirSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { ffmpegSource } from "./others.mjs";
import { pictures } from "./pictures.mjs";
import { ratio } from "./quality.mjs";
import { median } from "./stats.mjs";

const options = process.argv.slice(2).filter(a => a.startsWith("--")), [out = "bench/results/native.json", ...folders] = process.argv.slice(2).filter(a => !a.startsWith("--")), option = name => options.find(a => a.startsWith(`--${name}=`))?.slice(name.length + 3);
const wanted = option("cpu") ?? "9V74", parts = (folders.length ? folders : ["bench/local"]).flatMap(f => readdirSync(f, { recursive: true }).filter(n => /(^|\/)native-\w+-\d+\.json$/.test(n)).map(n => JSON.parse(readFileSync(join(f, n))))).sort((a, b) => b.cpu.includes(wanted) - a.cpu.includes(wanted));
const files = parts.filter(f => f.step !== "memory"); // The CPU doesn't matter for the memory, so it has its own machines.
const kindOf = new Map(pictures.map(p => [p.id, p.row ?? p.group])), of = (step, side = 360) => files.filter(f => f.step === step && f.side === side), round = (n, digits = 3) => Number.isFinite(n) ? +n.toFixed(digits) : null, problems = [];
/** Every picture once, from the first file that has it */
const merged = list => { const rows = new Map(); for (const f of list) for (const [id, row] of Object.entries(f.rows)) if (!rows.has(id)) { if (row.failed) problems.push(`${id} (${f.step}): ${row.failed}`); else rows.set(id, { row, file: f }); } return [...rows].sort((a, b) => a[0] < b[0] ? -1 : 1); };
const start = f => f.start.f1[0], used = new Set();

/** [ms of CPU, ms on the clock, bytes, SSIMULACRA2 with a Lanczos filter as the reference, with averages] */
const result = (m, way = m) => !m || m.error || way.error ? null : [round(way.t[0]), round(way.t[1]), m.bytes, m.score ?? null, m.averaged ?? null];
const memories = new Map(merged(parts.filter(f => f.step === "memory")));
/** The largest memory in MB of 1,048,576 bytes: [Kotsubu, sharp, FFmpeg]. Kotsubu and sharp are without what Node.js needs to do nothing. Who has no result has no memory. */
function memory(id, side, r) {
    const m = memories.get(id); if (!m) return {};
    const { row: { [side]: all }, file } = m, node = median(file.empty);
    return { memory: ["k", "s", "f"].map(e => {
        if (r[e].error) return null;
        if (all[e].error) { problems.push(`${id} (memory, ${side}, ${e}): ${all[e].error}`); return null; }
        if (all[e].bytes !== r[e].bytes) problems.push(`${id} (memory, ${side}, ${e}): ${all[e].bytes} bytes instead of ${r[e].bytes}`);
        return round((median(all[e].most) - (e === "f" ? 0 : node)) / 1024, 1);
    }) };
}
const whole = merged(of("whole")).map(([id, { row, file }]) => {
    used.add(file.cpu);
    const sizes = [360, 1000].map(side => {
        const r = row[side], f = result(r.f, r.f1), errors = Object.fromEntries(["k", "s", "f"].filter(e => r[e].error).map(e => [e, r[e].error]));
        // Without what FFmpeg needs to start: the time of a server that would keep it running
        return ["s" + side, { k: result(r.k), s: result(r.s), f: f && [round(Math.max(.1, f[0] - start(file))), ...f.slice(1)], process: r.kp?.t?.[0] ?? null, fast: r.s0?.t?.[0] ?? null, ffmpeg: r.f1?.t?.[0] ?? null, ...memory(id, side, r), ...r.k.moves && { moves: { k: r.k.moves, s: r.s.moves, f: r.f.moves } }, ...Object.keys(errors).length && { errors } }];
    });
    return { id, kind: kindOf.get(id), ...row.source[0] > 1 && { source: row.source }, ...Object.fromEntries(sizes) };
});

/** Our bytes at the same score as a part of those of the other one, minus 1. `best` is the setting that needs the fewest bytes for this picture. */
const equal = Object.fromEntries([360, 1000].map(side => [side, merged(of("equal", side)).map(([id, { row }]) => {
    const least = (format, ids) => { const all = ids.map(i => ratio(row[format].k, row[format][i], p => p[1])).filter(v => v !== null); return all.length ? round(Math.max(...all) - 1, 4) : null; }, exact = (format, other) => row[format][other] && row[format].k ? round(row[format].k[0] / row[format][other][0] - 1, 4) : null;
    return { id, kind: kindOf.get(id), webp: { s: least("webp", ["s"]), sfast: row.webp.sfast ? least("webp", ["sfast"]) : null, sbest: least("webp", ["s", "sbest"]), f: least("webp", ["f"]), fbest: least("webp", ["f", "f-none", "f-photo", "f-picture", "f-drawing"]) }, jpeg: { s: least("jpeg", ["s"]), sbest: least("jpeg", ["s", "sbest"]), f: least("jpeg", ["f-420"]), fbest: least("jpeg", ["f-420", "f-444"]) },
        png: { s: exact("png", "s"), sbest: exact("png", "sbest"), f: exact("png", "f"), fbest: exact("png", "fbest") }, lossless: { s: exact("lossless", "s"), sbest: exact("lossless", "sbest"), f: exact("lossless", "f"), fbest: exact("lossless", "fbest") } };
})]).filter(([, list]) => list.length));

/** What each option changes: [time, bytes] as a part of those without it, and the difference of the score */
const changed = merged(of("options")).map(([id, { row, file }]) => {
    used.add(file.cpu);
    const changes = {};
    for (const [name, r] of Object.entries(row)) {
        const [format, quality, what] = name.split("/"), base = row[`${format}/${quality}/default`];
        if (!what || what === "default" || r.error || !base || base.error) continue;
        // Compared with the version before, it's the default that changes.
        const [a, b] = what === "before" ? [base, r] : [r, base]; changes[name] = [round(a.t[1] / b.t[1]), round(a.bytes / b.bytes), a.score !== undefined && b.score !== undefined ? round(a.score - b.score, 2) : null];
    }
    return { id, kind: kindOf.get(id), changes, ...row.same && { same: Object.fromEntries(Object.entries(row.same).map(([k, v]) => [k, [round(v.t[1]), v.bytes]])) } };
});

const servers = of("server"), server = servers[0]?.server && { cpus: servers[0].cpus, start: servers[0].server.start, rate: Object.fromEntries(Object.entries(servers[0].server.rate).map(([k, v]) => [k, median(v)])), memory: Object.fromEntries(Object.entries(servers[0].server.memory).map(([k, v]) => [k, { usual: round(median(Object.values(v.most)), 1), most: Math.max(...Object.values(v.most)) }])), installed: servers[0].server.installed };
if (servers[0]) used.add(servers[0].cpu);
if (problems.length) console.log(problems.join("\n"));
const first = files[0], count = pictures.length - whole.length - new Set(files.flatMap(f => f.absent)).size;
assert(options.includes("--partial") || count <= 0, `${count} pictures have no result`);
const line = r => JSON.stringify(r), list = rows => `[\n${rows.map(line).join(",\n")}\n]`;
writeFileSync(out, `{ "date": ${line(files.map(f => f.date).sort().at(-1))}, "version": ${line(JSON.parse(readFileSync("package.json")).version)}, "before": ${line(files.find(f => f.before)?.before ?? null)}, "cpu": ${line([...used])}, "node": ${line(first.node)},
"sharp": ${line({ version: first.sharp.sharp, vips: first.sharp.vips, webp: first.sharp.webp, threads: first.sharpThreads })}, "ffmpeg": ${line({ version: "9.1", build: first.ffmpeg, source: ffmpegSource })},
"server": ${line(server ?? null)},
"whole": ${list(whole)},
"equal": {${Object.entries(equal).map(([side, rows]) => `"${side}": ${list(rows)}`).join(",\n")}},
"options": ${list(changed)} }
`);
console.log(`${whole.length} pictures in whole, ${Object.entries(equal).map(([s, l]) => `${l.length} at equal quality (${s})`).join(", ")}, ${changed.length} with options; ${[...used].join(", ")}`);
