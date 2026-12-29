// node bench/runtimes/join.mjs FOLDER OUT.json: one file of all turns, and a table. The first runtime is V8 with the usual module, and all others are compared with it.
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, readFileSync, readdirSync, writeFileSync } from "node:fs";
import { cpus } from "node:os";
import { dirname, join } from "node:path";
import { median, quantile } from "../stats.mjs";

const { version } = JSON.parse(readFileSync("package.json"));
const [folder, out] = process.argv.slice(2), at = process.env.AT ?? "build/runtimes", linesOf = name => existsSync(join(folder, name)) ? readFileSync(join(folder, name), "utf8").trim().split("\n") : [];
// Each runtime: its name, what makes the machine code, and where the package is from
const about = {
    "v8": ["Node.js", "V8", "https://nodejs.org"],
    "bun": ["Bun", "JavaScriptCore", "https://github.com/oven-sh/bun"],
    "spidermonkey": ["SpiderMonkey", "the engine of Firefox", "https://archive.mozilla.org/pub/firefox/releases/"],
    "wasmtime-cranelift": ["Wasmtime", "Cranelift", "https://github.com/bytecodealliance/wasmtime"],
    "wasmtime-winch": ["Wasmtime", "Winch", "https://github.com/bytecodealliance/wasmtime"],
    "wasmer-cranelift": ["Wasmer", "Cranelift", "https://github.com/wasmerio/wasmer"],
    "wasmer-singlepass": ["Wasmer", "Singlepass", "https://github.com/wasmerio/wasmer"],
    "wasmer-llvm": ["Wasmer", "LLVM", "https://github.com/wasmerio/wasmer"],
    "wasmedge-aot": ["WasmEdge", "LLVM", "https://github.com/WasmEdge/WasmEdge"],
    "wamr-aot": ["WAMR", "LLVM", "https://github.com/wasm-micro-runtime/wasm-micro-runtime"],
    "wazero": ["wazero", "its compiler", "https://github.com/wazero/wazero"],
    "go": ["Kotsubu for Go", "wazero", "https://pkg.go.dev/github.com/cp-20/kotsubu/go"],
};
const short = x => x == null ? null : Number(x.toPrecision(4)), megabytes = x => x == null ? null : short(x * 1.048576), key = j => j.status ? "no result" : [j.width, j.height, j.frames, j.size, j.hash].join();
const compiled = new Map(linesOf("compile.txt").filter(l => !l.includes(" failed: ")).map(l => { const [name, , memory] = l.split(" "); return [name, Number(memory)]; }));
const left = [["compile.txt", " failed: ", "doesn't compile"], ["stopped.txt", " stopped: ", "stops with an error"]].flatMap(([file, mark, what]) => [...new Map(linesOf(file).filter(l => l.includes(mark)).map(l => [l.slice(0, l.indexOf(mark)), l.slice(l.indexOf(mark) + mark.length).trim()]))].map(([id, why]) => ({ id, why: `${what}: ${why}` })));
const turns = Object.groupBy(readdirSync(folder).filter(f => /-\d\.json$/.test(f)), f => f.slice(0, -7)), read = f => JSON.parse(readFileSync(join(folder, f)));
const reference = read(turns["v8-usual"][0]).jobs, still = name => read(`${name}-m.json`), rounds = Number(process.env.ROUNDS ?? 12), skipped = Number(process.env.SKIPPED ?? 4);
const runtimes = Object.keys(about).flatMap(id => ["usual", "plain"].map(module => ({ id, module, files: turns[`${id}-${module}`] }))).filter(r => r.files).map(({ id, module, files }) => {
    const list = files.map(read), of = name => { const values = list.map(t => t[name]).filter(x => x != null); return values.length ? short(median(values)) : null; }, each = name => reference.map((j, i) => j.status ? null : short(median(list.map(t => t.jobs[i][name]))));
    const [name, engine, source] = about[id], found = /\d[\w.-]*/.exec(list[0].runtime)[0], own = id === "go";
    return { id: `${id}-${module}`, name, version: own ? version : found, engine: own ? `${engine} ${found}` : engine, source, module, compile: of("compile"), compileMemory: megabytes(compiled.get(`${id}-${module}`)), cached: of("cached"), instance: of("instance"),
        first: each("first"), warm: each("ms"), memory: megabytes(still(`${id}-${module}`).high), files: megabytes(still(`${id}-${module}`).input), other: reference.flatMap((j, i) => list.every(t => key(t.jobs[i]) === key(j)) ? [] : [i]) };
});
const modules = Object.fromEntries(["usual", "plain"].map(m => { const file = readFileSync(join(at, m, "raster.wasm")); return [m, { sha256: createHash("sha256").update(file).digest("hex"), bytes: file.length }]; }));
const conversions = reference.map(j => { const [id, size, format] = j.name.split(" "); return { id, size: Number(size), format, ...j.status && { error: j.status } }; });
mkdirSync(dirname(out), { recursive: true });
writeFileSync(out, JSON.stringify({ version, commit: execFileSync("git", ["rev-parse", "--short", "HEAD"], { encoding: "utf8" }).trim(), machine: cpus()[0].model, cpus: 1, date: new Date().toISOString().slice(0, 10), turns: turns["v8-usual"].length, rounds, skipped, memoryOf: still("v8-usual").jobs[0].name, modules, conversions, runtimes, left }) + "\n");

const usual = runtimes[0], good = conversions.flatMap((c, i) => c.error ? [] : [i]), n = (x, digits = 0) => x == null ? "–" : x.toFixed(digits);
console.log(`${conversions.length} conversions, ${good.length} with a picture. Times: median and 10 to 90 % of the times of V8\n`);
for (const r of runtimes) { const f = good.map(i => r.warm[i] / usual.warm[i]); console.log(`${r.id.padEnd(26)} ${n(median(f), 2)} (${n(quantile(f, .1), 2)} to ${n(quantile(f, .9), 2)}), compile ${n(r.compile)} ms, from a cache ${n(r.cached, 1)} ms, memory ${n(r.memory)} MB, ${r.other.length ? `OTHER BYTES in ${r.other.length}: ${r.other.slice(0, 5).map(i => reference[i].name).join(", ")}` : "the same bytes"}`); }
for (const { id, why } of left) console.log(`${id}: ${why}`);
