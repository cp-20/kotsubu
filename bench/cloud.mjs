// node bench/cloud.mjs [--every=N]: how much longer conversions take on Cloudflare Workers
//
// Needs an account at Cloudflare, `npx wrangler login`, and the results of verify.mjs. It uploads a
// Worker with a random name, sends it pictures, reads their CPU times from its log, and deletes it.
//
// Accounts with the free plan shouldn't exceed its 10 ms for each request often. So this only takes
// pictures that need little time here, begins with the fastest ones, leaves out those that would
// probably come close to 10 ms there, sends at most 300 requests, and stops if two take too long.
// cloud-requests.json has the times of all requests, also after it has stopped.
import assert from "node:assert/strict";
import { execFileSync, spawn } from "node:child_process";
import { randomBytes } from "node:crypto";
import { cpSync, mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { setTimeout as pause } from "node:timers/promises";
import { compatibilityDate } from "../scripts/workerd.mjs";
import { folder, groups, pictures } from "./pictures.mjs";
import { median, quantile } from "./report.mjs";
import { scope, settings } from "./settings.mjs";

const LIMIT = 10, SAFE = 7, HERE = 4, ROUNDS = 5, BATCH = 20, REQUESTS = 300;
const { root } = scope(), local = JSON.parse(readFileSync(join(root, "results.json"))), main = settings[0];
const time = p => local.results[main.id][p.id]?.kotsubu?.[0];

// Pictures of all kinds, from the fastest to the slowest one that should fit
const chosen = groups.flatMap(({ id }) => {
    const list = pictures.filter(p => p.group === id && time(p) <= HERE).sort((a, b) => time(a) - time(b)), count = Math.min(8, list.length);
    return Array.from({ length: count }, (_, i) => list[Math.floor(i * (list.length - 1) / Math.max(1, count - 1))]);
}).sort((a, b) => time(a) - time(b));
assert(chosen.length >= 10 && chosen.length * ROUNDS <= REQUESTS, `${chosen.length} pictures are too few or too many`);

const cwd = join(root, "workers/cloud"), name = "kotsubu-benchmark-" + randomBytes(6).toString("hex"), token = randomBytes(24).toString("hex");
rmSync(cwd, { recursive: true, force: true });
mkdirSync(cwd, { recursive: true });
cpSync("bench/worker.mjs", join(cwd, "worker.mjs"));
// Compiling functions for the first time doesn't belong to a request.
writeFileSync(join(cwd, "transform.mjs"), `import { convert, warmUp } from "kotsubu";\nawait warmUp();\nexport { convert as transform };\n`);
writeFileSync(join(cwd, "index.mjs"), `import worker from "./worker.mjs";
export default { fetch: (request, env) => request.headers.get("x-token") === env.TOKEN && Date.now() < ${Date.now() + 36e5}
    ? worker.fetch(request) : new Response(null, { status: 404 }) };\n`);
writeFileSync(join(cwd, "wrangler.json"), JSON.stringify({ name, main: "index.mjs", compatibility_date: compatibilityDate, minify: true, workers_dev: true, vars: { TOKEN: token } }));

const wrangler = resolve("node_modules/.bin/wrangler"), env = { ...process.env, WRANGLER_SEND_METRICS: "false", CI: "1" };
const run = (...args) => execFileSync(wrangler, args, { cwd, env, encoding: "utf8", stdio: "pipe" });
let log, start;
const seen = new Map(), requests = []; // What Cloudflare took for each request: [picture, milliseconds, outcome]
try {
    const deployed = run("deploy"), url = deployed.match(/https:\/\/\S+\.workers\.dev/)?.[0];
    start = Number(deployed.match(/Startup Time: (\d+) ms/)?.[1]);
    assert(url && start, "There is no address or no startup time in the output of wrangler.");
    log = spawn(wrangler, ["tail", name, "--format", "json"], { cwd, env, stdio: ["ignore", "pipe", "ignore"] });
    let text = "";
    log.stdout.setEncoding("utf8").on("data", part => {
        // One object after another, each with a last line of its own
        const events = (text += part).split(/(?<=^\}\n)/m);
        text = events.at(-1).endsWith("}\n") ? "" : events.pop();
        for (const event of events.map(JSON.parse)) seen.set(Number(new URL(event.event.request.url).searchParams.get("n")), event);
    });

    let sent = 0;
    const send = async p => {
        assert(sent < REQUESTS, "Too many requests.");
        const n = ++sent, path = `/${main.format}/${main.quality}/${main.width}/${main.width}?n=${n}`;
        const response = await fetch(url + path, { method: "POST", headers: { "x-token": token }, body: p ? readFileSync(join(folder, p.file)) : new Uint8Array(1) });
        await response.arrayBuffer();
        await pause(120);
        // Some of Cloudflare's servers don't know a new Worker yet, although others do.
        if (response.status === 404) { await pause(3000); return send(p); }
        return [n, response.status];
    };
    // Until its log arrives here
    for (let i = 0; !seen.size; i++) { assert(i < 30, "There is no log."); await send(); await pause(1000); }

    // Nearly the longest time there for a millisecond here. Cloudflare only tells whole milliseconds, so the fastest pictures don't count.
    const ratio = () => quantile(requests.filter(([p]) => time(p) >= 1).map(([p, ms]) => ms / time(p)), .9) ?? 2;
    for (let at = 0; at < ROUNDS * chosen.length; at += BATCH) {
        const batch = [], longest = SAFE / ratio();
        for (let i = at; i < Math.min(at + BATCH, ROUNDS * chosen.length); i++) {
            const p = chosen[i % chosen.length];
            if (time(p) <= longest) batch.push([p, ...await send(p)]);
        }
        for (let i = 0; i < 100 && !batch.every(([, n]) => seen.has(n)); i++) await pause(200);
        for (const [p, n] of batch) if (seen.has(n)) requests.push([p, seen.get(n).cpuTime, seen.get(n).outcome]);
        const slow = requests.filter(([, ms, outcome]) => ms > LIMIT || outcome !== "ok");
        assert(slow.length < 2, `Two requests took more than ${LIMIT} ms or failed: ${slow.map(([p, ms, outcome]) => `${p.id} ${ms} ms (${time(p)} here) ${outcome}`).join(", ")}`);
        for (const [p, , status] of batch) assert.equal(status, 200, `${p.id}: ${status}`);
    }

    const mean = list => list.reduce((a, b) => a + b, 0) / list.length, round = x => +x.toFixed(2);
    const cpu = Object.fromEntries(chosen.map(p => [p.id, requests.filter(r => r[0] === p).map(r => r[1])]));
    const measured = chosen.filter(p => time(p) >= 1 && cpu[p.id].length > 2), ratios = measured.map(p => mean(cpu[p.id]) / time(p));
    assert(measured.length >= 10, "Most of the log is missing.");
    const result = { date: new Date().toISOString().slice(0, 10), factor: round(median(ratios)), low: round(quantile(ratios, .1)), high: round(quantile(ratios, .9)), start,
        times: Object.fromEntries(measured.map(p => [p.id, round(mean(cpu[p.id]))])) };
    writeFileSync(join(root, "cloud.json"), JSON.stringify(result, null, 2) + "\n");
    console.log(`${sent} requests, and times for ${requests.length} of them, ${requests.filter(r => r[1] > LIMIT).length} over ${LIMIT} ms. Cloudflare takes ${result.factor} times as long, mostly from ${result.low} to ${result.high} times.`);
} finally {
    log?.kill();
    run("delete", "--name", name, "--force");
    writeFileSync(join(root, "cloud-requests.json"), JSON.stringify({ start, requests: requests.map(([p, ms, outcome]) => [p.id, time(p), ms, outcome]) }) + "\n");
}
