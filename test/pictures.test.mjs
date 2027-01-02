// Data centers near each other share their results, with a model of Workers Cache
import assert from "node:assert/strict";
import { cpSync, mkdtempSync, rmSync } from "node:fs";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, test } from "node:test";
import { fileURLToPath } from "node:url";
import { metadata } from "kotsubu";
import sharp from "sharp";
import { bundle, worker } from "../scripts/workerd.mjs";

const here = name => fileURLToPath(new URL(name, import.meta.url)), folder = mkdtempSync(join(tmpdir(), "kotsubu-pictures-"));
cpSync(here("../dist"), join(folder, "dist"), { recursive: true });
cpSync(here("pictures"), folder, { recursive: true });
const pause = ms => new Promise(done => setTimeout(done, ms));
const photo = await sharp(Buffer.from(Array.from({ length: 3 * 900 * 600 }, (_, i) => 128 + 90 * Math.sin(i / 997) + i * 7919 % 31)), { raw: { width: 900, height: 600, channels: 3 } }).jpeg({ quality: 92 }).toBuffer();
// Large enough to become a small picture while it comes
const large = await sharp(photo).resize(3600, 2400, { kernel: "nearest" }).jpeg({ quality: 95 }).toBuffer();
let cuts = 0;
/** The connection ends after two thirds of it. */
const cut = (response, headers) => { response.writeHead(200, { "Content-Type": "image/jpeg", ...headers }); response.write(large.subarray(0, large.length * 2 / 3), () => setTimeout(() => response.destroy(), 50)); };
const origin = createServer(async ({ url }, response) => url.startsWith("/large") ? cuts > 0 && cuts-- ? cut(response, url === "/large-length.jpg" ? { "Content-Length": large.length } : {}) : response.writeHead(200, { "Content-Type": "image/jpeg", "Content-Length": large.length }).end(large) : url === "/slow.jpg" && await pause(500) || url === "/broken.jpg" ? response.writeHead(200, { "Content-Type": "image/jpeg" }).end("no picture") : response.writeHead(200, { "Content-Type": "image/jpeg", "Content-Length": photo.length }).end(photo));
await new Promise(done => origin.listen(0, "127.0.0.1", done));
const app = worker(bundle(folder, "worker.mjs"), { bindings: { ORIGIN: `http://127.0.0.1:${origin.address().port}/` }, additionalUnboundDurableObjects: [{ className: "Images", useSQLite: true }] });
after(async () => { await app.dispose(); origin.close(); rmSync(folder, { recursive: true, force: true }); });

const ask = async (path, headers = {}) => { const answer = await app.dispatchFetch("http://example.com/" + path, { headers: { Accept: "image/avif,image/webp,*/*", ...headers } }); return { status: answer.status, headers: answer.headers, tag: answer.headers.get("ETag"), data: Buffer.from(await answer.arrayBuffer()) }; };
/** What has happened since the last time */
const log = async () => JSON.parse((await ask("log")).data), set = more => ask("set?" + new URLSearchParams(more));
/** Until nothing of earlier pictures happens any more. It would be in the list of the next one. */
async function calm() { for (let left = 50; left; left--) { await pause(200); if (!(await log()).length) return; } throw new Error("something still happens"); }
/** Until the smaller file has come, and everybody can have it */
async function settled(path) { const first = await ask(path); for (let i = 0; i < 100; i++) { await pause(50); const now = await ask(path); if (now.tag !== first.tag) { await pause(100); return [first, now]; } } throw new Error("no smaller file"); }

test("another data center gets the smaller file without a conversion", async () => {
    const [first, small] = await settled("open/photo.jpg?w=300");
    assert(small.data.length < first.data.length);
    await log();
    await set({ elsewhere: "yes" });
    const other = await ask("open/photo.jpg?w=300");
    assert(other.data.equals(small.data));
    assert.deepEqual([other.tag, other.headers.get("Content-Type"), (await metadata(new Uint8Array(other.data))).width], [small.tag, "image/avif", 300]);
    const events = await log();
    assert(!events.includes("convert"), events.join());
    // Nothing of how it came here, and the rest of its time
    assert.deepEqual([...other.headers.keys()].filter(name => /kotsubu|cf-/i.test(name)), []);
    const left = Number(/max-age=(\d+)/.exec(other.headers.get("Cache-Control"))[1]);
    assert(left > 86000 && left <= 86400, other.headers.get("Cache-Control"));
    // Who has it already gets a short answer.
    assert.equal((await ask("open/photo.jpg?w=300", { "If-None-Match": small.tag })).status, 304);
    // Somebody else's picture at the same path, on another host
    assert.notEqual((await app.dispatchFetch("http://another.example/open/photo.jpg?w=300", { headers: { Accept: "image/avif,image/webp,*/*" } }).then(async answer => (await answer.arrayBuffer(), await log()))).includes("convert"), false);
    await set({ elsewhere: "yes", mode: "old" });
    const rest = Number(/max-age=(\d+)/.exec((await ask("open/photo.jpg?w=300")).headers.get("Cache-Control"))[1]);
    assert(rest > 85000 && rest <= 85400, `${rest} s`);
    await set({ mode: "on" });
});

test("no visitor waits for the second file of another picture", async () => {
    // Here, all objects share one thread, so nobody would notice it by the time. On Cloudflare, each one works on its own, and a second file takes up to a second.
    const places = async () => JSON.parse((await ask("places")).data), paths = Array.from({ length: 8 }, (_, i) => `open/photo.jpg?w=${350 + i}`);
    await places();
    await Promise.all(paths.map(settled));
    const all = await places(), of = kind => new Set(all.filter(([what]) => what === kind).map(([, id]) => id)), visitors = of("visitor"), seconds = of("second");
    assert.deepEqual([all.filter(([what]) => what === "second").length, visitors.size > 1, seconds.size > 1], [8, true, true]);
    for (const one of seconds) assert(!visitors.has(one), "An object makes pictures for visitors and second files.");
});

test("if the object for second files ends, the first file stays for ten minutes", async () => {
    await set({ mode: "dies" });
    const path = "open/photo.jpg?w=362", first = await ask(path);
    await pause(700);
    assert.equal((await ask(path)).tag, first.tag);
    await set({ mode: "on", aged: "yes" });
    await ask(path);
    let now;
    for (let i = 0; i < 100 && (now = await ask(path)).tag === first.tag; i++) await pause(50);
    await set({ aged: "no" });
    assert(now.data.length < first.data.length);
});

test("the larger first file is never shared for long", async () => {
    // Visitors here get both files, one after the other. Others only get the last one.
    await set({ mode: "on" });
    await log();
    const path = "open/photo.jpg?w=330", [, small] = await settled(path);
    await pause(300);
    const shared = (await log()).filter(what => /^kept .*width%22%3A330/.test(what));
    assert.equal(shared.length, 1, shared.join());
    await set({ elsewhere: "yes" });
    await log();
    assert.equal((await ask(path)).tag, small.tag);
    assert(!(await log()).includes("convert"));
    // If there was no time for a smaller one, others get the first one, but only for ten minutes. Here, it stays.
    await set({ mode: "busy" });
    await log();
    const busy = "open/photo.jpg?w=331", first = await ask(busy), life = answer => Number(/max-age=(\d+)/.exec(answer.headers.get("Cache-Control"))[1]);
    await pause(300);
    assert.deepEqual([(await ask(busy)).tag, life(await ask(busy))], [first.tag, 86400]);
    // Nobody could replace it there before that.
    const [kept] = (await log()).filter(what => /^kept .*width%22%3A331/.test(what)), seconds = Number(kept.split(" ").at(-1));
    assert(seconds > 590 && seconds <= 600, kept);
    await set({ elsewhere: "yes" });
    await log();
    const other = await ask(busy);
    assert.equal(other.tag, first.tag);
    assert(!(await log()).includes("convert"));
    assert(life(other) > 86000, `${life(other)} s`);
    // After that, nobody else gets it from there.
    await set({ elsewhere: "yes", mode: "old" });
    await ask(busy);
    assert((await log()).includes("convert"));
    // Whoever has it here gets it at once, and the smaller one comes for the next ones.
    await set({ mode: "on", aged: "yes" });
    await log();
    assert.equal((await ask(busy)).tag, first.tag);
    let now;
    for (let i = 0; i < 100 && (now = await ask(busy)).tag === first.tag; i++) await pause(50);
    assert(now.data.length < first.data.length);
    assert.equal(now.headers.get("X-Kotsubu-Again"), null);
    const events = await log();
    assert.deepEqual([events.filter(what => what === "alone").length, events.includes("convert")], [1, false]);
    assert(now.data.equals((await ask(busy + "&effort=small")).data));
    await set({ mode: "on" });
});

test("nobody gets a part of a picture from there, and no cache keeps one", async () => {
    for (const [i, mode] of ["torn", "cut"].entries()) {
        const path = `open/photo.jpg?w=${340 + i}&effort=small`, right = await ask(path);
        await pause(300);
        await set({ elsewhere: "yes", mode });
        await log();
        assert((await ask(path)).data.equals(right.data), mode);
        assert((await log()).includes("convert"));
        await pause(300);
        await set({ elsewhere: "no", mode: "on" });
        assert((await ask(path)).data.equals(right.data), `${mode}, in the cache of this data center`);
    }
});

test("a source that ends in the middle leaves nothing that others could get", async () => {
    for (const [i, name] of ["large", "large-length"].entries()) {
        const path = `open/${name}.jpg?effort=small&w=${350 + i}`, broken = path.replace("w=35", "w=36"), whole = await ask(path.replace("open", "secret"), { Cookie: "friend=yes" });
        assert.equal(whole.headers.get("Content-Type"), "image/avif");
        // Once: the second try has all of it.
        cuts = 1;
        await log();
        assert((await ask(path)).data.equals(whole.data), name);
        assert.equal(cuts, 0);
        assert.equal((await log()).filter(what => what === "convert").length, 2, "it began with the first part");
        await pause(300);
        await set({ elsewhere: "yes" });
        assert((await ask(path)).data.equals(whole.data), name);
        assert(!(await log()).includes("convert"));
        // Each time: only a note stays here, and nothing at all elsewhere.
        await set({ elsewhere: "no" });
        cuts = Infinity;
        await ask(broken).catch(() => {});
        await pause(300);
        assert.equal((await log()).filter(what => what === "ask").length, 1);
        cuts = 0;
        await set({ elsewhere: "yes" });
        const later = await ask(broken);
        assert.deepEqual([later.headers.get("Content-Type"), (await metadata(new Uint8Array(later.data))).width], ["image/avif", 360 + i]);
        assert.equal((await log()).filter(what => what === "convert").length, 1);
        await set({});
    }
});

test("if the answer from there takes longer, the picture is made meanwhile, and whoever is first has won", async () => {
    await calm();
    await set({ mode: "slow" });
    const began = Date.now(), made = await ask("open/photo.jpg?w=301"), events = await log();
    assert.equal((await metadata(new Uint8Array(made.data))).width, 301);
    assert(Date.now() - began < 650, `${Date.now() - began} ms`);
    assert(events.includes("convert") && !events.includes("answer") && events.filter(what => what === "source").length === 1, events.join());
    // The other way round: the source takes longer than somebody nearby.
    await set({ mode: "on" });
    const path = "open/slow.jpg?w=301&effort=small", small = await ask(path);
    await pause(300);
    await set({ elsewhere: "yes", mode: "later" });
    await log();
    const soon = Date.now(), other = await ask(path);
    assert(other.data.equals(small.data));
    const ms = Date.now() - soon, seen = await log();
    assert(ms < 400, `${ms} ms ${seen.join()}`);
    // Nobody needs the other one any more, so it isn't shared, either.
    await pause(900);
    assert.equal([...seen, ...await log()].filter(what => what === "ask").length, 1);
    await set({ mode: "on" });
});

test("somebody's own code still decides who may see a picture", async () => {
    const friend = { Cookie: "friend=yes" }, path = "secret/photo.jpg?w=302";
    await ask(path, friend);
    await pause(1500);
    for (const elsewhere of ["no", "yes"]) { await set({ elsewhere }); assert.deepEqual([(await ask(path)).status, (await ask(path)).data.length, (await ask(path, friend)).status], [401, 0, 200]); }
    await set({});
});

test("private pictures and problems stay where they are", async () => {
    for (const path of ["open/photo.jpg?w=303&says=private,max-age=60", "open/photo.jpg?w=303&says=no-store", "open/broken.jpg?w=303"]) {
        await log();
        await ask(path);
        await pause(300);
        // Only the question if somebody nearby has it
        assert.equal((await log()).filter(what => what === "ask").length, 1, path);
    }
});

test("without an answer from there, everything is as before", async () => {
    for (const [i, mode] of ["broken", "stuck"].entries()) {
        await set({ mode });
        const began = Date.now(), answer = await ask(`open/photo.jpg?w=${310 + i}`);
        assert.deepEqual([answer.status, (await metadata(new Uint8Array(answer.data))).width], [200, 310 + i]);
        assert(Date.now() - began < 3000);
    }
    // Workers Cache isn't on, as on your own computer. One question shows that.
    await set({ mode: "off" });
    await ask("open/photo.jpg?w=320");
    await pause(1500);
    await log();
    for (const w of [321, 322]) assert.equal((await ask(`open/photo.jpg?w=${w}`)).status, 200);
    assert(!(await log()).includes("ask"));
});
