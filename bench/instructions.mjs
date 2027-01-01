// node bench/instructions.mjs [--smoke | --every=N] [--avif] BEFORE=DIST NOW=DIST...: how many instructions conversions take in workerd
//
// With --avif, all pictures become AVIF files, and those that are one already become WebP files.
//
// Times differ from run to run, also on the same computer, but these numbers only by about 0.1 %. So a minute is enough to find
// out that a build got slower. Node.js can't tell that: V8 checks each access to the memory in workerd, but not in Node.js, so
// the same change can help one of them and not the other. The change of the time is about half as large as that of these numbers.
//
// Needs Linux and perf, on a computer that lets it count instructions. Most virtual machines don't. PERF=/path/to/perf uses another one.
import { strict as assert } from "node:assert";
import { spawn } from "node:child_process";
import { once } from "node:events";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { join, resolve } from "node:path";
import { setTimeout as sleep } from "node:timers/promises";
import { bundle, compatibilityDate } from "../scripts/workerd.mjs";
import { present, scope } from "./pictures.mjs";

const builds = process.argv.slice(2).filter(a => !a.startsWith("--")).map(a => a.split("=")), workerd = createRequire(import.meta.url)("workerd").default, { there } = present(scope().chosen);
assert(builds.length > 1 && builds.every(b => b.length === 2), "Give each build a name and the folder with its modules, such as before=/path/to/dist");
const avif = process.argv.includes("--avif"), entry = avif ? "worker.mjs" : "lite-worker.mjs";
const jobs = there.filter(p => avif || p.kind !== "avif").flatMap(p => [360, 1000].map(width => ({ name: `${p.id} ${width}`, width, format: avif && p.kind !== "avif" ? "avif" : "webp", path: p.path })));

/** A server with a build. It has a single thread for JavaScript and WebAssembly. */
async function serve(name, dist) {
    const folder = join("bench/local/instructions", name);
    mkdirSync(folder, { recursive: true });
    writeFileSync(join(folder, "index.mjs"), `import { convert, warmUp } from ${JSON.stringify(resolve(dist, entry))};
await warmUp();
export default { async fetch(request) {
    const [, side, format] = new URL(request.url).pathname.split("/"), width = Number(side);
    return new Response((await convert(request.body, { width, height: width, quality: 80, format })).data);
} };`);
    const { root, parts } = bundle(folder), modules = parts.map(({ name }) => `(name = "${name}", ${name.endsWith(".wasm") ? "wasm" : "esModule"} = embed "${name}")`);
    writeFileSync(join(root, "config.capnp"), `using Workerd = import "/workerd/workerd.capnp";
const config :Workerd.Config = (
    services = [(name = "main", worker = (modules = [${modules}], compatibilityDate = "${compatibilityDate}"))],
    sockets = [(name = "http", address = "127.0.0.1:0", http = (), service = "main")]);`);
    const server = spawn(workerd, ["serve", "--control-fd=3", "config.capnp"], { cwd: root, stdio: ["ignore", "ignore", "inherit", "pipe"] });
    // If counting fails: it has our output open, and whoever reads that would wait forever.
    process.on("exit", () => server.kill("SIGKILL"));
    let said = "", port;
    while (!port) port = /"port":\s*(\d+)/.exec(said += (await once(server.stdio[3], "data"))[0])?.[1];
    return { server, port };
}

/** Millions of instructions for each conversion, after enough of them for V8 to have its fastest code */
async function count({ server, port }, { width, format, path }) {
    const body = readFileSync(path);
    const convert = async () => { const answer = await fetch(`http://127.0.0.1:${port}/${width}/${format}`, { method: "POST", body }); await answer.arrayBuffer(); return answer.ok; };
    // Kotsubu refuses a few of the pictures.
    if (!await convert()) return;
    // Long ones, such as animations, run the same code much more often each time.
    const begin = performance.now();
    await convert();
    const rounds = Math.max(2, Math.min(12, Math.ceil(600 / (performance.now() - begin))));
    for (let i = 0; i < 2 * rounds; i++) await convert();
    const perf = spawn(process.env.PERF ?? "perf", ["stat", "-x,", "-e", "instructions:u", "-t", String(server.pid)], { stdio: ["ignore", "ignore", "pipe"] }), closed = once(perf, "close");
    let said = "";
    perf.stderr.on("data", data => said += data);
    await sleep(150);
    for (let i = 0; i < rounds; i++) await convert();
    perf.kill("SIGINT");
    await closed;
    const instructions = Number(said.match(/^(\d+),/m)?.[1]);
    assert(instructions, "perf cannot count instructions here: " + said);
    return instructions / rounds / 1e6;
}

// The builds don't slow each other down: a thread takes the same instructions next to others.
const counts = await Promise.all(builds.map(async ([name, dist]) => {
    const running = await serve(name, dist), row = [];
    for (const job of jobs) row.push(await count(running, job));
    running.server.kill("SIGKILL");
    return row;
}));
const [base] = counts, percent = factor => `${((factor - 1) * 100).toFixed(1)} %`.padStart(10), used = jobs.map((_, i) => i).filter(i => counts.every(row => row[i]));
const line = (name, millions, cells) => console.log(name.padEnd(24), millions.padStart(8), cells.join(""));
line("Millions of instructions", builds[0][0], builds.slice(1).map(([name]) => name.padStart(10)));
for (const i of used) line(jobs[i].name, base[i].toFixed(1), counts.slice(1).map(row => percent(row[i] / base[i])));
line("All of them", "", counts.slice(1).map(row => percent(Math.exp(used.reduce((sum, i) => sum + Math.log(row[i] / base[i]), 0) / used.length))));
