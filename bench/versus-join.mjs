// node bench/versus-join.mjs [--smoke | --every=N] [--commit=NAME] [--cpu=NAME] [OUT.json FOLDER...]: one file from the parts that
// versus.mjs and quality.mjs have written, usually results.json next to them. FOLDER is where parts of several computers are.
//
// Several parts can have the same pictures. Then the times from the CPU of --cpu (9V74) count.
// Sizes are in bytes and times in ms, as they were measured. A value that doesn't exist is left out.
import assert from "node:assert/strict";
import { readFileSync, readdirSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { groups as kinds, page, scope } from "./pictures.mjs";
import { automatic, writers } from "./quality.mjs";
import { median } from "./stats.mjs";

const { chosen, complete, root } = scope(), options = process.argv.slice(2).filter(a => a.startsWith("--")), [out = join(root, "results.json"), ...given] = process.argv.slice(2).filter(a => !a.startsWith("--")), folders = given.length ? given : [root];
const option = name => options.find(a => a.startsWith(`--${name}=`))?.slice(name.length + 3);
const json = file => JSON.parse(readFileSync(file));
const round = (n, digits = 2) => n === undefined || !Number.isFinite(n) ? undefined : +n.toFixed(digits);

const files = folders.flatMap(f => readdirSync(f, { recursive: true }).filter(n => /(^|\/)(times|scores|quality)-\d+\.json$/.test(n)).map(n => json(join(f, n))));
const timed = files.filter(f => f.step === "times"), scored = files.filter(f => f.step === "scores"), written = Object.assign({}, ...files.filter(f => f.step === "quality").map(f => f.pictures));
const counts = Object.entries(Object.groupBy(timed, f => f.cpu)).map(([cpu, list]) => [cpu, new Set(list.map(f => f.part)).size]);
const wanted = option("cpu") ?? "9V74", best = f => f.cpu.includes(wanted) ? 0 : 1;
const times = {}, scores = {}, cpuOf = {};
for (const f of timed.toSorted((a, b) => best(b) - best(a))) for (const [id, row] of Object.entries(f.rows)) { times[id] = row; cpuOf[id] = f.cpu; }
for (const f of scored) Object.assign(scores, f.rows);
console.log("parts of the times by CPU:", JSON.stringify(Object.fromEntries(counts)));

// Another computer may have got a file that is missing on one.
const absent = new Set(files.flatMap(f => f.absent ?? []).filter(id => !times[id] || !scores[id])), missing = chosen.filter(p => !absent.has(p.id) && (!times[p.id] || !scores[p.id])).map(p => p.id);
if (absent.size) console.log("without a file:", [...absent].join(", "));
assert(!missing.length || options.includes("--partial"), `No results for ${missing.length} pictures: ${missing.slice(0, 10).join(", ")}`);

// A still picture of an animation isn't a conversion of it. Its time and its bytes would only be those of one frame.
for (const id of Object.keys(times)) for (const width of [360, 1000]) for (const engine of ["k", "o"]) {
    const { moves, [engine]: made } = scores[id]?.[width] ?? {};
    if (moves?.[0] > 1 && made?.moves?.[0] === 1) {
        times[id][width][engine] = { error: "STILL" };
        made.error = "STILL";
        for (const row of Object.values(times[id].table ?? {})) row[engine] = { error: "STILL" };
    }
}

const problems = [];
const pictures = chosen.filter(p => !missing.includes(p.id) && !absent.has(p.id)).map(p => {
    const t = times[p.id], s = scores[p.id], errors = {}, result = {};
    for (const width of [360, 1000]) {
        const a = t[width], b = s[width], row = result["s" + width] = {};
        for (const id of ["k", "o"]) {
            if (!a[id].error !== !b[id].error) problems.push(`${p.id} ${width} ${id}: only one step has the error ${a[id].error ?? b[id].error}`);
            if (a[id].error) { errors[id] ??= a[id].error; continue; }
            if (id === "k" && !b[id].error && a[id].bytes !== b[id].bytes) problems.push(`${p.id} ${width} ${id}: ${a[id].bytes} and ${b[id].bytes} bytes`);
            // The other package has a lower quality for the times of still pictures.
            row[id] = [round(a[id].ms, 3), b[id].bytes ?? a[id].bytes, b[id].score ?? null, b[id].memory ?? null];
            if (a[id].ms === null) problems.push(`${p.id} ${width} ${id}: no time`);
        }
        if (row.k && row.o && a.k.size !== a.o.size) problems.push(`${p.id} ${width}: ${a.k.size} against ${a.o.size} pixels`);
        if (b.k80?.bytes) row.k80 = [b.k80.bytes, b.k80.score ?? null];
        if (width === 360 && a.fast && !a.fast.error) row.fast = [round(a.fast.ms, 3), a.fast.bytes];
        if (a.auto && !a.auto.error) row.auto = [round(a.auto.ms, 3), a.auto.bytes, a.auto.type];
        if (a.avif && !a.avif.error) row.avif = [round(a.avif.ms, 3), a.avif.bytes];
        // An animated PNG file only tells its number of frames. A single frame has no duration and no repetitions. A result can have fewer
        // frames than its source, because one that changes nothing makes the one before longer.
        for (const id of ["k", "o"]) if (b.moves && b[id].moves && !a[id].error) {
            const wanted = b.moves[0] === 1 ? [1] : b.moves, made = b[id].moves.slice(0, wanted.length);
            if (made[0] > wanted[0] || (made[0] === 1) !== (wanted[0] === 1) || String(made.slice(1)) !== String(wanted.slice(1))) problems.push(`${p.id} ${width} ${id}: frames, ms, repetitions ${made} instead of ${wanted}`);
        }
    }
    return { id: p.id, kind: p.row ?? p.group, title: p.title, author: p.author, license: p.license, page: page(p), format: p.kind, w: s.w ?? p.width, h: s.h ?? p.height, frames: s[360].moves?.[0] ?? p.frames, bytes: s.input ?? p.bytes,
        ...result, ...(written[p.id]?.auto ? { auto: automatic(written[p.id]) } : {}), ...(Object.keys(errors).length ? { errors } : {}) };
});

// Medians of the pictures that both packages convert
const table = [], groups = Object.groupBy(pictures.filter(p => times[p.id].table), p => p.kind);
for (const width of [128, 360, 640, 1000]) for (const format of ["webp", "jpeg", "png"]) for (const [kind, list] of Object.entries(groups)) {
    const rows = list.map(p => format === "webp" && times[p.id][width] || times[p.id].table[`${width} ${format}`]).filter(r => r && !r.k.error && !r.o.error);
    if (rows.length) table.push({ width, format, kind, k: round(median(rows.map(r => r.k.ms)), 3), o: round(median(rows.map(r => r.o.ms)), 3), kBytes: Math.round(median(rows.map(r => r.k.bytes))), oBytes: Math.round(median(rows.map(r => r.o.bytes))) });
}

const steady = timed.filter(f => best(f) === Math.min(...timed.map(best))), first = id => round(median(steady.flatMap(f => f.first).filter(f => f.engine === id).map(f => f.ms)));
const start = id => round(median(steady.flatMap(f => f.start?.[id] ?? f.first.filter(f => f.engine === id).map(f => f.started))), 1);
const cloud = json("bench/results/cloud.json"), version = name => json(`node_modules/${name}/package.json`).version;
const used = new Set(pictures.map(p => p.kind));
const count = Object.keys(written).length;
const result = { date: timed.map(f => f.date).sort().at(-1), complete, commit: option("commit"), version: json("package.json").version, other: { name: "wasm-image-optimization", version: version("wasm-image-optimization") },
    cpu: [...new Set(pictures.map(p => cpuOf[p.id]))], cloud: { factor: cloud.factor, low: cloud.low, high: cloud.high, date: cloud.date }, worker: timed[0].worker, start: { k: start("k"), o: start("o"), empty: start("empty") }, first: { k: first("k"), o: first("o") }, ...(count ? { writers: writers(Object.values(written)) } : {}), kinds: kinds.filter(k => used.has(k.id)).map(({ id, name, note }) => ({ id, name, note })) };
const lines = list => "[\n" + list.map(x => JSON.stringify(x)).join(",\n") + "\n]";
writeFileSync(out, `${JSON.stringify(result).slice(0, -1)},\n"pictures": ${lines(pictures)},\n"table": ${lines(table)}\n}\n`);
json(out);
console.log(`${pictures.length} pictures, ${missing.length} missing, CPUs ${result.cpu.join(" + ")}`);
if (problems.length) console.log(`Look at these ${problems.length}:\n${problems.join("\n")}`);
