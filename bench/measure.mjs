import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { cpSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { performance } from "node:perf_hooks";
import { bundle, compatibilityDate, worker } from "../scripts/workerd.mjs";
import { digest } from "../scripts/assets.mjs";
import { engines, groups, qualities, schedule, seed } from "./schedule.mjs";
import { memoryWorker } from "./heap.mjs";

const smoke = process.argv.includes("--smoke");
const trials = smoke ? 1 : 2;
const rounds = smoke ? 1 : 4;
const batchSize = smoke ? 2 : 4;
const root = resolve("bench/local", smoke ? "smoke" : "run");
const output = join(root, "outputs");
const read = file => readFileSync(file, "utf8");
const json = path => JSON.parse(read(path));
const version = name => json("node_modules/" + name + "/package.json").version;
const affinity = pid => read("/proc/" + pid + "/status").match(/Cpus_allowed_list:\s*(\S+)/)[1];
const cpu = affinity("self");
assert.match(cpu, /^\d+$/, "Run via npm run bench to bind the whole process tree to one CPU.");
mkdirSync(output, { recursive: true });

const sources = {
    kotsubu: 'export { convert as transform } from "kotsubu";',
    lite: 'export { convert as transform } from "kotsubu/lite";',
    keep: 'export { optimize as transform } from "kotsubu";',
    ...Object.fromEntries([["v208", "wasm-image-optimization-208"], ["v215", "wasm-image-optimization"]]
        .map(([key, name]) => [key, 'import { optimizeImage } from "' + name + '/workerd";' +
            'export function transform(image, options) {' +
            ' return optimizeImage({ image, ...options, animation: true, fit: "contain" }); }'])),
};

function build(engine) {
    const cwd = join(root, engine);
    mkdirSync(cwd, { recursive: true });
    cpSync("bench/worker.mjs", join(cwd, "index.mjs"));
    writeFileSync(join(cwd, "transform.mjs"), sources[engine]);
    return bundle(cwd);
}

function pids() {
    return read("/proc/thread-self/children").trim().split(/\s+/)
        .filter(pid => pid && read("/proc/" + pid + "/comm").trim() === "workerd");
}
function memory(pid) {
    const s = read("/proc/" + pid + "/status");
    return { rss: Number(s.match(/^VmRSS:\s*(\d+)/m)[1]), high: Number(s.match(/^VmHWM:\s*(\d+)/m)[1]) };
}
function ticks(pid) {
    const [cpu, wait] = read("/proc/" + pid + "/schedstat").split(" ");
    return [Number(cpu), Number(wait)];
}
async function start(build) {
    const before = pids();
    const app = worker(build);
    try {
        await app.ready;
        const children = pids().filter(pid => !before.includes(pid));
        assert.equal(children.length, 1, "Expected exactly one new workerd process.");
        const [pid] = children;
        assert.equal(affinity(pid), cpu);
        return { app, pid, idle: memory(pid).rss };
    } catch (error) {
        await app.dispose();
        throw error;
    }
}

// Measure workerd's main thread outside the isolate. The Worker clock is
// deliberately coarse. The latency sample includes local request transport.
async function request({ app, pid }, image, [w, h], q, n = 1) {
    const url = "http://localhost/?w=" + w + "&h=" + h + "&q=" + q + "&n=" + n;
    const [c0, w0] = ticks(pid);
    const t = performance.now();
    const response = await app.dispatchFetch(url, { method: "POST", body: image });
    const data = Buffer.from(await response.arrayBuffer());
    const elapsed = performance.now() - t;
    const [c1, w1] = ticks(pid);
    assert(c1 > c0 && w1 >= w0 && elapsed > 0, "Invalid scheduler sample");
    return {
        sample: [Math.round((c1 - c0) / 1000), Math.round(elapsed * 1000), Math.round((w1 - w0) / 1000)],
        data, status: response.status, action: response.headers.get("x-action"),
        type: response.headers.get("content-type"),
    };
}

const list = json("bench/fixtures/cases.json");
const cases = smoke ? groups.map(group => list.find(c => c.group === group)) : list;
const inputs = new Map(cases.map(item => {
    const path = join("bench/fixtures", item.file);
    assert.equal(digest(path), item.sha256);
    return [item.id, readFileSync(path)];
}));
const builds = Object.fromEntries([...engines, "lite"].map(engine => [engine, build(engine)]));
const results = new Map();
const heaps = [];
const processes = [];
console.log("Bundles ready. " + trials * rounds * cases.length * engines.length * qualities.length + " measured single requests, plus a batch pass and a memory probe.");

for (let trial = 0; trial < trials; trial++) {
    for (const group of groups) {
        const batch = cases.filter(item => item.group === group);
        const workers = {};
        try {
            const order = trial % 2 ? engines.slice().reverse() : engines;
            for (const engine of order) workers[engine] = await start(builds[engine]);
            // Run every case once before sampling. Save the actual bytes for
            // validation with an independent decoder. Assert deterministic
            // output across warm-ups, trials and repeated measurements.
            for (let round = -1; round < rounds; round++) {
                for (const { item, q, sequence } of schedule(batch, trial, round + 1)) {
                    const input = inputs.get(item.id);
                    for (const engine of sequence) {
                        const r = await request(workers[engine], input, item.target, q);
                        const id = [item.id, q, engine].join(".");
                        const hash = createHash("sha256").update(r.data).digest("hex");
                        if (!results.has(id)) {
                            assert.equal(round, -1);
                            results.set(id, {
                                id: item.id, engine, q, bytes: r.data.length, action: r.action,
                                type: r.type, status: r.status, sha256: hash, samples: [], batches: [],
                            });
                            writeFileSync(join(output, id), r.data);
                        }
                        const row = results.get(id);
                        assert.equal(r.status, row.status, id + " status");
                        assert.equal(r.action, row.action, id + " action");
                        assert.equal(r.type, row.type, id + " MIME");
                        assert.equal(hash, row.sha256, id + " output bytes");
                        if (engine === "keep" && r.status === 200)
                            assert(r.data.length <= input.length, id + " violated size policy");
                        if (round >= 0) row.samples.push(r.sample);
                    }
                }
            }
            for (const engine of engines) {
                const instance = workers[engine];
                assert.equal(affinity(instance.pid), cpu);
                const { rss, high } = memory(instance.pid);
                const control = [];
                await request(instance, inputs.get(batch[0].id), batch[0].target, 0);
                for (const item of batch) {
                    const r = await request(instance, inputs.get(item.id), item.target, 0);
                    assert.equal(r.status, 200);
                    control.push(r.sample);
                }
                processes.push({ trial, group, engine, idle: instance.idle, rss, high, control });
            }
            for (const { item, q, sequence } of schedule(batch, trial, rounds + 1)) {
                for (const engine of sequence) {
                    const r = await request(workers[engine], inputs.get(item.id), item.target, q, batchSize);
                    const id = [item.id, q, engine].join(".");
                    const row = results.get(id);
                    assert.equal(r.status, row.status);
                    assert.equal(createHash("sha256").update(r.data).digest("hex"), row.sha256, id);
                    row.batches.push(r.sample);
                }
            }
            console.log("Trial " + (trial + 1) + " · " + group + " complete");
        } finally {
            for (const { app } of Object.values(workers)) await app.dispose();
        }
    }
}

// Probe memory in fresh processes after the performance experiment. The
// extra JS references can affect garbage collection, never timing or RSS.
for (const group of groups) {
    const batch = cases.filter(c => c.group === group);
    for (const engine of engines) {
        const app = memoryWorker(builds[engine]);
        let maximum = 0;
        try {
            for (const { item, q } of schedule(batch, 0, 0)) {
                const [w, h] = item.target;
                const url = "http://localhost/?w=" + w + "&h=" + h + "&q=" + q + "&n=1";
                const response = await app.dispatchFetch(url, { method: "POST", body: inputs.get(item.id) });
                const data = Buffer.from(await response.arrayBuffer());
                const row = results.get([item.id, q, engine].join("."));
                assert.equal(response.status, row.status);
                assert.equal(createHash("sha256").update(data).digest("hex"), row.sha256);
                const capacity = Number(response.headers.get("x-linear-bytes"));
                assert(capacity > 0 && capacity % 65536 === 0);
                maximum = Math.max(maximum, capacity);
            }
            heaps.push({ engine, group, maximum });
        } finally {
            await app.dispose();
        }
    }
}
const summary = {
    schema: 1, trials, rounds, batchSize, seed, qualities, smoke,
    environment: {
        platform: process.platform, arch: process.arch, cpu: read("/proc/cpuinfo")
            .match(/^model name\s*:\s*(.*)$/m)?.[1]?.trim() ?? process.arch,
        logicalCPUs: 1, node: process.versions.node, workerd: version("workerd"),
        wrangler: version("wrangler"), miniflare: version("miniflare"), compatibilityDate,
        kotsubu: json("package.json").version, v208: version("wasm-image-optimization-208"),
        v215: version("wasm-image-optimization"),
    },
    bundles: Object.fromEntries(Object.entries(builds).map(([key, { bytes, gzip, parts }]) =>
        [key, { bytes, gzip, modules: parts.length - 1 }])),
    cases, processes, heaps, rows: [...results.values()],
};
writeFileSync(join(root, "measure.json"), JSON.stringify(summary) + "\n");
