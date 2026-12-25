// node bench/measure.mjs [--smoke | --every=N] [NAME=PACKAGE_FOLDER ...]: how long every conversion takes
//
// All engines run in local workerd, on one CPU, and convert a picture one after another before the
// next one. More engines are other builds of Kotsubu. Results go to bench/local/run.
//
// The whole run takes more than an hour. If it stops, the next one goes on with the first group
// that isn't finished. --every=8 only takes every eighth picture, and --smoke only one of each
// group. These have folders of their own.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { cpSync, existsSync, mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { performance } from "node:perf_hooks";
import { bundle, compatibilityDate, worker } from "../scripts/workerd.mjs";
import { memoryWorker } from "./heap.mjs";
import { folder, groups } from "./pictures.mjs";
import { scope, settings } from "./settings.mjs";

const { smoke, complete, chosen, root } = scope();
const others = process.argv.slice(2).filter(a => !a.startsWith("--")).map(a => a.split(/=(.*)/));
const read = file => readFileSync(file, "utf8"), json = file => JSON.parse(read(file));
const version = name => json(`node_modules/${name}/package.json`).version;
const cpu = read("/proc/self/status").match(/Cpus_allowed_list:\s*(\S+)/)[1];
assert.match(cpu, /^\d+$/, "npm run bench keeps everything on one CPU. Use that, or taskset.");
rmSync(join(root, "workers"), { recursive: true, force: true });

// As the README recommends it. The other library has nothing like warmUp().
const kotsubu = from => `import { convert, warmUp } from ${JSON.stringify(from)};\nawait warmUp();\nexport { convert as transform };`;
const engines = {
    // Next to other builds, this one needs a name of its own: they can have the same version.
    kotsubu: { name: "Kotsubu " + (others.length ? "of this checkout" : json("package.json").version), code: kotsubu("kotsubu"), own: true },
    ...Object.fromEntries(others.map(([name, path]) => [name, { name: "Kotsubu " + name, code: kotsubu(resolve(path, "worker.mjs")), own: true }])),
    other: { name: "wasm-image-optimization " + version("wasm-image-optimization"), code: `import { optimizeImage } from "wasm-image-optimization/workerd";
export const transform = (image, options) => optimizeImage({ image, ...options, animation: true, fit: "contain" })
    .then(r => r ?? Promise.reject(new Error("no result")));` },
};
function build(id, code) {
    const cwd = join(root, "workers", id);
    mkdirSync(cwd, { recursive: true });
    cpSync("bench/worker.mjs", join(cwd, "index.mjs"));
    writeFileSync(join(cwd, "transform.mjs"), code);
    return bundle(cwd);
}
for (const [id, engine] of Object.entries(engines)) engine.build = build(id, engine.code);

// What is there from an earlier run only counts if it had the same engines and settings.
const digest = data => createHash("sha256").update(data).digest("hex");
const key = digest(JSON.stringify([Object.entries(engines).map(([id, { build }]) => [id, build.modules.map(m => digest(readFileSync(m.path)))]), settings]));
const finished = join(root, "finished.json");
const done = existsSync(finished) && json(finished).key === key ? json(finished) : { key, groups: {} };
if (!Object.keys(done.groups).length) rmSync(join(root, "outputs"), { recursive: true, force: true });

const pids = () => read("/proc/thread-self/children").trim().split(/\s+/).filter(pid => pid && read(`/proc/${pid}/comm`).trim() === "workerd");
const used = pid => Number(read(`/proc/${pid}/schedstat`).split(" ")[0]);

async function start(engine) {
    const before = pids(), app = worker(engine.build);
    await app.ready;
    const [pid, ...more] = pids().filter(pid => !before.includes(pid));
    assert(pid && !more.length, "There should be exactly one new process.");
    return { app, pid };
}

/** The time of workerd's main thread, seen from outside: the clock inside of a Worker stands still. */
async function send({ app, pid }, data, path) {
    const c = used(pid), t = performance.now();
    const response = await app.dispatchFetch("http://localhost/" + path, { method: "POST", body: data });
    const body = Buffer.from(await response.arrayBuffer());
    return { cpu: (used(pid) - c) / 1e6, wall: performance.now() - t, body, response };
}

const heaps = [];
const started = performance.now(), target = s => `${s.format}/${s.quality}/${s.width}/${s.width}`;
for (const group of groups) {
    if (done.groups[group.id]) continue;
    const list = chosen.filter(p => p.group === group.id), running = {}, rows = [], empty = {}, firsts = [];
    // The first request of a new isolate also pays for everything that happens only once.
    for (const [id, engine] of Object.entries(engines)) for (let i = 0; i < (smoke ? 1 : 3); i++) {
        const fresh = await start(engine), p = list[i % list.length];
        await send(fresh, readFileSync(join(folder, p.file)), "none/0/1/1");
        const r = await send(fresh, readFileSync(join(folder, p.file)), target(settings[0]));
        firsts.push({ engine: id, id: p.id, cpu: +r.cpu.toFixed(3) });
        await fresh.app.dispose();
    }
    for (const [id, engine] of Object.entries(engines)) running[id] = await start(engine);
    for (const [index, p] of list.entries()) for (const s of settings) {
        if (index % s.every) continue;
        const data = readFileSync(join(folder, p.file)), mine = {}, path = `${s.format}/${s.quality}/`;
        // Our result says which size is right for the picture. Everybody makes the same one.
        const first = await send(running.kotsubu, data, target(s)), size = first.response.headers.get("x-size")?.replace("x", "/");
        const names = Object.keys(engines).filter(id => engines[id].own || s.compare);
        const rounds = smoke ? 1 : first.cpu > 100 ? 2 : 5;
        for (let round = -1; round < rounds; round++) {
            for (const id of round % 2 ? names : names.toReversed()) {
                // After more than a second, one more time says enough.
                if (round > 0 && mine[id].cpu.at(-1) > 1000) continue;
                const r = await send(running[id], data, engines[id].own || !size ? target(s) : path + size), ok = r.response.status === 200;
                const hash = ok ? digest(r.body) : undefined;
                const row = mine[id] ??= { id: p.id, setting: s.id, engine: id, ...(ok ? { bytes: r.body.length, sha256: hash, type: r.response.headers.get("content-type") } : { error: String(r.body) }), cpu: [], wall: [] };
                // With less memory left, a result can be another one. The first one counts.
                if (hash !== row.sha256 && !row.several) { row.several = true; console.log(`${id} makes ${p.id} (${s.id}) in different ways`); }
                if (round >= 0) { row.cpu.push(+r.cpu.toFixed(3)); row.wall.push(+r.wall.toFixed(3)); }
                else if (ok) { const file = join(root, "outputs", id, s.id, p.id); mkdirSync(dirname(file), { recursive: true }); writeFileSync(file, r.body); }
            }
            // The same request, but nothing is converted
            if (s === settings[0] && round >= 0) (empty[p.id] ??= []).push(+(await send(running.kotsubu, data, "none/0/1/1")).cpu.toFixed(3));
        }
        rows.push(...Object.values(mine));
    }
    for (const { app } of Object.values(running)) await app.dispose();
    done.groups[group.id] = { rows, empty, firsts };
    writeFileSync(finished, JSON.stringify(done));
    console.log(`${group.name}: ${list.length} pictures, ${((performance.now() - started) / 1000).toFixed(0)} s`);
}

// Memory, in processes of their own because the probe costs time.
for (const [id, engine] of Object.entries(engines)) for (const group of groups) {
    const app = memoryWorker(engine.build);
    let most = 0;
    for (const p of chosen.filter(p => p.group === group.id)) {
        const response = await app.dispatchFetch("http://localhost/" + target(settings[0]), { method: "POST", body: readFileSync(join(folder, p.file)) });
        await response.arrayBuffer();
        most = Math.max(most, Number(response.headers.get("x-linear-bytes")));
    }
    heaps.push({ engine: id, group: group.id, bytes: most });
    await app.dispose();
}

const parts = groups.map(g => done.groups[g.id]);
writeFileSync(join(root, "measure.json"), JSON.stringify({
    complete, date: new Date().toISOString().slice(0, 10),
    machine: { cpu: read("/proc/cpuinfo").match(/^model name\s*:\s*(.*)$/m)?.[1].trim(), node: process.versions.node, workerd: version("workerd"), compatibilityDate },
    engines: Object.fromEntries(Object.entries(engines).map(([id, { name, build }]) => [id, { name, bundle: build.bytes, gzip: build.gzip }])),
    lite: build("lite", kotsubu("kotsubu/lite")).bytes, empty: Object.assign({}, ...parts.map(part => part.empty)), firsts: parts.flatMap(part => part.firsts), heaps, rows: parts.flatMap(part => part.rows),
}));
rmSync(finished);
