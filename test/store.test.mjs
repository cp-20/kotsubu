// Files that stay when their time is over, and when the cache has lost them
import assert from "node:assert/strict";
import { cpSync, existsSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, test } from "node:test";
import { fileURLToPath } from "node:url";
import { folder } from "kotsubu/nodejs";
import { memory, serve } from "kotsubu/serve";
import sharp from "sharp";
import { bundle, worker } from "../scripts/workerd.mjs";

const here = name => fileURLToPath(new URL(name, import.meta.url)), { version } = JSON.parse(readFileSync(here("../package.json"), "utf8"));
const rooms = [], room = name => { const at = mkdtempSync(join(tmpdir(), name)); rooms.push(at); return at; };
after(() => { for (const at of rooms) rmSync(at, { recursive: true, force: true }); });
// The storage of an object, in workerd
const home = room("kotsubu-store-");
cpSync(here("../dist"), join(home, "dist"), { recursive: true });
cpSync(here("store"), home, { recursive: true });
const photo = await sharp(Buffer.from(Array.from({ length: 3 * 900 * 600 }, (_, i) => 128 + 90 * Math.sin(i / 997) + i * 7919 % 31)), { raw: { width: 900, height: 600, channels: 3 } }).jpeg({ quality: 92 }).toBuffer();
writeFileSync(join(home, "photo.mjs"), `export default ${JSON.stringify(photo.toString("base64"))};`);
const app = worker(bundle(home, "worker.mjs"), { additionalUnboundDurableObjects: [{ className: "Images", useSQLite: true }] });
after(() => app.dispose());
// Before any test changes the time
await app.ready;

const text = new TextDecoder(), quiet = () => new Promise(setImmediate), DAY = 86400, WEEK = 7 * DAY;

/** A website with one picture. Each conversion gives another file, so the tests see whether somebody has made it again. */
function website({ headers = { ETag: '"1"', "Cache-Control": "public, max-age=1000" }, server, ...options } = {}) {
    const files = new Map(), log = [], works = [], now = { status: 200, headers }, cache = memory();
    const store = {
        async match(key) { log.push("read"); const one = files.get(key); return one && new Response(one.data, { headers: one.headers }); },
        async put(key, response) { log.push("write"); files.set(key, { data: await response.arrayBuffer(), headers: [...response.headers] }); },
        async delete(key) { log.push("delete"); files.delete(key); },
    };
    let made = 0, lost = cache;
    const images = serve({ cache: { match: key => lost.match(key), put: (key, one) => lost.put(key, one), delete: key => lost.delete(key) }, store, onError() {}, after: one => { works.push(one); }, heavy: async () => { log.push("make"); return { data: new TextEncoder().encode(`file ${++made}`), contentType: "image/webp" }; }, ...server });
    const source = () => { log.push("source"); if (now.fails) throw new Error("no connection"); return new Response(now.status === 200 ? "a photo" : null, { status: now.status, headers: { "Content-Type": "image/jpeg", ...now.headers } }); };
    return {
        files, now, log,
        /** What a visitor gets, and what happened before the answer and after it */
        async ask(sent = {}, others = {}) {
            log.length = 0;
            const answer = await images(new Request("https://example.com/a", { headers: sent }), { source, width: 100, format: "webp", ...options, ...others }), before = [...log];
            log.length = 0;
            for (let one; one = works.shift();) await one;
            await quiet();
            assert.deepEqual([...answer.headers.keys()].filter(name => /kotsubu-(?!error)/.test(name)), []);
            return { status: answer.status, text: text.decode(await answer.arrayBuffer()), says: answer.headers.get("Cache-Control"), tag: answer.headers.get("ETag"), before: before.join(), after: log.join(), all: [...before, ...log].join() };
        },
        /** The cache has nothing any more. */
        lose() { lost = memory(); },
    };
}
const only = (answer, ...names) => Object.fromEntries(names.map(name => [name, answer[name]]));

test("when its time is over, the next visitor gets the old file at once, and nobody makes it again if the source is the same", async t => {
    t.mock.timers.enable({ apis: ["Date"] });
    const { ask, files } = website(), first = await ask();
    assert.deepEqual(only(first, "text", "before", "after"), { text: "file 1", before: "read,source,make", after: "write" });
    t.mock.timers.tick(999_000);
    assert.deepEqual(only(await ask(), "text", "before", "after"), { text: "file 1", before: "", after: "" });
    t.mock.timers.tick(2_000);
    const late = await ask();
    assert.deepEqual(only(late, "status", "text", "says", "tag", "all"), { status: 200, text: "file 1", says: "public, max-age=60", tag: first.tag, all: "read,source" });
    // With its whole time again
    assert.deepEqual(only(await ask(), "text", "says", "before"), { text: "file 1", says: "public, max-age=1000", before: "" });
    t.mock.timers.tick(999_000);
    assert.equal((await ask()).before, "");
    assert.equal(files.size, 1);
    // The store only hears of it once a day.
    const wrote = [];
    for (let i = 0; i < 3 * 24; i++) { t.mock.timers.tick(3_600_000); const { text, all } = await ask(); assert.deepEqual([text, all.replace(",write", "")], ["file 1", "read,source"]); if (all.includes("write")) wrote.push(i); }
    assert(wrote.length === 2 || wrote.length === 3, wrote.join());
});

test("a file that the cache has lost comes from the store, with the rest of its time", async t => {
    t.mock.timers.enable({ apis: ["Date"] });
    const { ask, lose } = website({ headers: { ETag: '"1"', "Cache-Control": "public, max-age=1000, s-maxage=3000" } });
    await ask();
    t.mock.timers.tick(400_000);
    lose();
    assert.deepEqual(only(await ask(), "text", "says", "before", "after"), { text: "file 1", says: "public, max-age=600, s-maxage=2600", before: "read", after: "" });
    assert.equal((await ask()).before, "", "it's in the cache again");
});

test("a new source becomes a new file, and only one visitor still gets the old one", async t => {
    t.mock.timers.enable({ apis: ["Date"] });
    for (const headers of [{ ETag: '"1"' }, { ETag: 'W/"1"' }, { "Last-Modified": "Sat, 02 Jan 2027 00:00:00 GMT", "Content-Length": "7" }, {}]) {
        const { ask, now } = website({ headers: { ...headers, "Cache-Control": "max-age=1000" } });
        await ask();
        if (headers.ETag) {
            // The same with a weak tag is the same.
            now.headers = { ...now.headers, ETag: 'W/"1"' };
            t.mock.timers.tick(1001_000);
            assert.equal((await ask()).all, "read,source");
            now.headers = { ...now.headers, ETag: '"2"' };
        } else if (headers["Last-Modified"]) now.headers = { ...now.headers, "Content-Length": "8" };
        t.mock.timers.tick(1001_000);
        assert.deepEqual(only(await ask(), "text", "says", "all"), { text: "file 1", says: "max-age=60", all: "read,source,source,make,write" });
        assert.deepEqual(only(await ask(), "text", "says", "before"), { text: "file 2", says: "max-age=1000", before: "" });
    }
});

test("no visitor waits for a slow source, and only one of them asks it", async t => {
    t.mock.timers.enable({ apis: ["Date"] });
    let asked = 0, slow;
    const files = new Map, works = [], images = serve({ cache: memory(), store: { match: async key => files.get(key)?.clone(), put: async (key, one) => { files.set(key, one); }, async delete() {} }, after: one => { works.push(one); }, heavy: async () => ({ data: new Uint8Array(3), contentType: "image/webp" }) });
    const ask = () => images(new Request("https://example.com/a"), { source: async () => { asked++; await slow; return new Response("a photo", { headers: { ETag: '"1"', "Content-Type": "image/jpeg" } }); }, format: "webp", cacheControl: "max-age=1000" });
    await ask();
    await Promise.all(works);
    t.mock.timers.tick(1001_000);
    let go;
    slow = new Promise(done => { go = done; });
    for (let i = 0; i < 3; i++) assert.equal((await ask()).headers.get("Cache-Control"), "max-age=60");
    assert.equal(asked, 2);
    // After a second, the others get it from the cache.
    await new Promise(done => setTimeout(done, 1100));
    files.clear();
    assert.equal((await ask()).headers.get("Cache-Control"), "max-age=60");
    go();
    await Promise.all(works);
    assert.deepEqual([(await ask()).headers.get("Cache-Control"), asked], ["max-age=1000", 2]);
});

test("nobody gets a picture that is gone, or that nobody may see any more", async t => {
    t.mock.timers.enable({ apis: ["Date"] });
    for (const status of [401, 403, 404, 410]) for (const late of [1001, WEEK + 1001]) {
        const { ask, now, files } = website();
        await ask();
        t.mock.timers.tick(late * 1000);
        now.status = status;
        const first = await ask();
        assert.deepEqual([first.status, first.text, files.size], late > WEEK ? [status, "", 0] : [200, "file 1", 0]);
        assert.deepEqual(only(await ask(), "status", "text"), { status, text: "" });
    }
    // The same if it becomes private
    for (const says of ["private, max-age=1000", "no-store"]) {
        const { ask, now, files } = website();
        await ask();
        t.mock.timers.tick(1001_000);
        now.headers = { ...now.headers, "Cache-Control": says };
        await ask();
        assert.equal(files.size, 0, says);
        assert.deepEqual(only(await ask(), "text", "says"), { text: "file 3", says });
    }
});

test("if the source doesn't answer, the old file stays, and somebody asks again a minute later", async t => {
    t.mock.timers.enable({ apis: ["Date"] });
    for (const [what, late] of [[{ fails: true }, 1001], [{ status: 500 }, 1001], [{ fails: true }, WEEK + 1001]]) {
        const { ask, now } = website();
        await ask();
        Object.assign(now, what);
        t.mock.timers.tick(late * 1000);
        for (let i = 0; i < 3; i++) {
            assert.deepEqual(only(await ask(), "status", "text", "says"), { status: 200, text: "file 1", says: "public, max-age=60" });
            assert.equal((await ask()).before, "");
            t.mock.timers.tick(61_000);
        }
        Object.assign(now, { fails: false, status: 200 });
        await ask();
        assert.deepEqual(only(await ask(), "text", "says"), { text: "file 1", says: "public, max-age=1000" });
    }
});

test("after a week, or as long as Cache-Control says, a visitor waits for the source, but not for a conversion", async t => {
    t.mock.timers.enable({ apis: ["Date"] });
    for (const [says, most] of [["max-age=1000", WEEK], ["max-age=1000, stale-while-revalidate=50", 50], ["max-age=1000, must-revalidate", 0], ["max-age=0, must-revalidate", 0]]) {
        const { ask, now } = website({ headers: { ETag: '"1"', "Cache-Control": says } }), life = says.startsWith("max-age=0") ? 0 : 1000;
        await ask();
        if (most) { t.mock.timers.tick((life + most - 1) * 1000); assert.equal((await ask()).says, says.replace("1000", "60"), says); }
        t.mock.timers.tick((life + most + 1) * 1000);
        const waited = await ask();
        assert.deepEqual([waited.text, waited.says, waited.all], ["file 1", says, most === WEEK ? "read,source,write" : "read,source"]);
        t.mock.timers.tick((life + most + 1) * 1000);
        now.headers = { ...now.headers, ETag: '"2"' };
        const fresh = await ask();
        assert.deepEqual([fresh.text, fresh.says, fresh.all.replace(",write", "")], ["file 2", says, "read,source,source,make"]);
    }
    // One whose time is always over is only written again once a day.
    const { ask } = website({ headers: { ETag: '"1"', "Cache-Control": "max-age=0, must-revalidate" } });
    const wrote = async () => (await ask()).all.includes("write");
    assert(await wrote());
    t.mock.timers.tick(DAY * 1000 + 1000);
    assert.deepEqual([await wrote(), await wrote()], [true, false]);
});

test("nothing stays that only some may see", async () => {
    const good = { ETag: '"1"', "Cache-Control": "public, max-age=1000" };
    for (const [what, headers, sent, more] of [["private", { ...good, "Cache-Control": "private, max-age=1000" }], ["no-store", { ...good, "Cache-Control": "no-store" }], ["no-cache", { ...good, "Cache-Control": "no-cache" }], ["a cookie", { ...good, "Set-Cookie": "a=b" }], ["Vary", { ...good, Vary: "Accept, Cookie" }], ["Vary with *", { ...good, Vary: "*" }], ["Authorization", { ETag: '"1"' }, { Authorization: "Bearer a" }], ["Authorization, too", { ETag: '"1"', "Cache-Control": "max-age=1000" }, { Authorization: "Bearer a" }], ["private for all", good, {}, { cacheControl: "private" }]]) {
        const { ask, files } = website({ headers });
        assert.equal((await ask(sent, more)).text, "file 1");
        assert.equal(files.size, 0, what);
    }
    for (const [headers, sent] of [[good, {}], [{ ...good, Vary: "Accept-Encoding" }, {}], [good, { Authorization: "Bearer a" }], [good, { Cookie: "a=b" }]]) {
        const { ask, files } = website({ headers });
        await ask(sent);
        assert.equal(files.size, 1);
    }
});

test("another version, and other settings, never get an old file", async () => {
    const { ask, files } = website();
    for (const more of [{}, { quality: 50 }, { width: 101 }, { effort: "small" }, { effort: "fast" }, { format: "png" }]) await ask({}, more);
    assert.equal(files.size, 6);
    for (const key of files.keys()) assert(key.startsWith(`https://example.com/.kotsubu/${version}/`), key);
});

test("a store that is slow, broken or full changes nothing else", async () => {
    const wait = ms => new Promise(done => setTimeout(done, ms));
    for (const [what, store, most] of [["slow", { match: async () => { await wait(600); }, async put() {}, async delete() {} }, 400], ["silent", { match: () => new Promise(() => {}), put: () => new Promise(() => {}), async delete() {} }, 400], ["broken", { match() { throw new Error("a"); }, put() { throw new Error("b"); }, delete() { throw new Error("c"); } }, 200]]) {
        const cache = memory(), works = [], images = serve({ cache, store, after: one => { works.push(one); }, heavy: async () => ({ data: new Uint8Array(3), contentType: "image/webp" }) }), ask = () => images(new Request("https://example.com/a"), { source: () => new Response("a photo", { headers: { "Content-Type": "image/jpeg" } }), format: "webp" }), began = Date.now();
        assert.equal((await ask()).status, 200, what);
        assert(Date.now() - began < most, `${what}: ${Date.now() - began} ms`);
        await quiet();
        await quiet();
        assert.equal((await ask()).status, 200);
    }
    for (const store of [{}, { match() {}, put() {} }]) assert.throws(() => serve({ heavy() {}, cache: memory(), store }), { code: "INVALID_OPTIONS" });
    assert.throws(() => serve({ heavy() {}, store: { match() {}, put() {}, delete() {} } }), { code: "INVALID_OPTIONS" });
});

test("only the last file stays", async () => {
    const file = name => ({ data: new TextEncoder().encode(name), contentType: "image/avif" });
    for (const [improve, right, unfinished] of [[async () => file("small"), ["small"]], [async () => undefined, ["first"]], [async () => ({ ...file("first"), unfinished: true }), []], [undefined, [], true]]) {
        const { ask, files } = website({ server: { heavy: async () => ({ ...file("first"), ...improve && { improve, held: true }, unfinished }) } });
        await ask();
        assert.deepEqual([...files.values()].map(({ data }) => text.decode(data)), right);
    }
});

test("for an address, the source only says that it's the same", async t => {
    t.mock.timers.enable({ apis: ["Date"] });
    const seen = [], sent = { ETag: '"1"', "Last-Modified": "Sat, 02 Jan 2027 00:00:00 GMT", "Content-Type": "image/jpeg", "Cache-Control": "max-age=1000" };
    t.mock.method(globalThis, "fetch", async (_, { headers } = {}) => { seen.push(headers?.["If-None-Match"], headers?.["If-Modified-Since"]); return headers ? new Response(null, { status: 304 }) : new Response("a photo", { headers: sent }); });
    const { ask } = website({ source: "https://example.com/photo.jpg" });
    await ask();
    t.mock.timers.tick(1001_000);
    assert.equal((await ask()).all, "read");
    assert.deepEqual(seen, [undefined, undefined, '"1"', sent["Last-Modified"]]);
});

test("files in a folder are still there in the next process", async () => {
    const at = join(room("kotsubu-folder-"), "a", "b"), put = (store, key, n, headers = {}) => store.put(key, new Response(new Uint8Array(n).fill(7), { headers: { "Content-Type": "image/webp", ...headers } })), size = async (store, key) => (await (await store.match(key))?.arrayBuffer())?.byteLength;
    assert.equal(await size(folder(at), "x"), undefined, "without a folder");
    await put(folder(at), "x\nä", 1000, { ETag: '"1"' });
    const found = await folder(at).match("x\nä");
    assert.deepEqual([found.headers.get("ETag"), found.headers.get("Content-Type"), Buffer.from(await found.arrayBuffer()).equals(Buffer.alloc(1000, 7))], ['"1"', "image/webp", true]);
    // Somebody reads and somebody writes at the same time: always a whole file
    const store = folder(at), sizes = new Set;
    await Promise.all(Array.from({ length: 60 }, async (_, i) => { await put(store, "both", i % 2 ? 5000 : 90_000); sizes.add(await size(folder(at), "both")); }));
    assert([...sizes].every(n => n === 5000 || n === 90_000), [...sizes].join());
    // A part of a file, and one that belongs to another name
    const [name] = readdirSync(at).filter(name => readFileSync(join(at, name)).includes('"name":"both"'));
    writeFileSync(join(at, name), readFileSync(join(at, name)).subarray(0, 3000));
    assert.equal(await size(store, "both"), undefined);
    writeFileSync(join(at, name), "");
    assert.equal(await size(store, "both"), undefined);
    await store.delete("x\nä");
    await store.delete("never there");
    assert.equal(await size(store, "x\nä"), undefined);
});

test("a folder has a limit, and only loses files of ours", async () => {
    const at = room("kotsubu-folder-"), store = folder(at, { bytes: 20_000 }), put = (key, n = 3000) => store.put(key, new Response(new Uint8Array(n))), has = async key => !!await store.match(key), pause = () => new Promise(done => setTimeout(done, 15));
    writeFileSync(join(at, "photo.jpg"), new Uint8Array(50_000));
    for (let i = 0; i < 6; i++) { await put("a" + i); await pause(); }
    // Somebody has asked for the oldest one.
    assert(await has("a0"));
    await pause();
    for (let i = 6; i < 9; i++) { await put("a" + i); await pause(); }
    assert.deepEqual([await has("a0"), await has("a1"), await has("a8")], [true, false, true]);
    const all = () => readdirSync(at).filter(name => name.endsWith(".kotsubu")).map(name => readFileSync(join(at, name)).length).reduce((a, b) => a + b);
    assert(all() <= 20_000, `${all()} bytes`);
    await put("large", 30_000);
    assert(!await has("large"));
    assert(existsSync(join(at, "photo.jpg")));
    for (const [path, options] of [[""], [undefined], ["a", { bytes: 0 }]]) assert.throws(() => folder(path, options), { code: "INVALID_OPTIONS" });
});

const run = async (...steps) => await (await app.dispatchFetch("http://example.com/disk", { method: "POST", body: JSON.stringify(steps) })).json();

test("an object counts its rows as Cloudflare does, and stops at its limits", async () => {
    const limits = { bytes: 1e6, rows: 100 };
    // Each file is one row, and the sums are another one. A file in the place of an old one is the same.
    const [a, b, c, sums, found, wrong, gone, none, last] = await run(["write", 1, "a", 5000, limits], ["write", 1, "a", 7000, limits], ["write", 2, "b", 5000, limits], ["sums"], ["read", 1, "a"], ["read", 1, "b"], ["erase", 1], ["read", 1, "a"], ["sums"]);
    assert.deepEqual([a, b, c].map(({ value, rows }) => [value, rows]), [[true, 2], [true, 2], [true, 2]]);
    assert.deepEqual([sums.value.rows, sums.value.bytes > 12_000 && sums.value.bytes < 12_200], [6, true]);
    assert.deepEqual([found.value, wrong.value ?? null, none.value ?? null], [7000, null, null]);
    assert.equal(gone.rows, 2);
    assert.deepEqual([last.value.rows, last.value.bytes > 5000 && last.value.bytes < 5100], [8, true]);
    // At the limit for a day, nothing is written any more, but everything is still there, and somebody can still take a file away.
    const many = await run(...Array.from({ length: 60 }, (_, i) => ["write", 100 + i, "n" + i, 100, limits]), ["sums"], ["read", 2, "b"], ["erase", 2], ["read", 2, "b"]), written = many.slice(0, 60);
    assert.deepEqual([written.filter(({ value }) => value).length, written.every(({ rows }, i) => rows === (i < 46 ? 2 : 0)), many[60].value.rows], [46, true, 100]);
    assert.deepEqual([many[61].value, many[62].rows, many[63].value ?? null], [5000, 2, null]);
    // The next day, it goes on.
    const [, next, after] = await run(["day", 1], ["write", 300, "z", 100, limits], ["sums"]);
    assert.deepEqual([next.value, after.value.rows], [true, 2]);
});

test("the oldest files of an object make room, and never with more rows than allowed", async () => {
    const limits = { bytes: 100_000, rows: 1000 };
    await run(["new"]);
    let rows = 0;
    for (let i = 0; i < 30; i++) rows += (await run(["write", i, "f" + i, 9000, limits]))[0].rows;
    const all = await run(...Array.from({ length: 30 }, (_, i) => ["read", i, "f" + i]), ["sums"]), there = all.slice(0, 30).map(({ value }) => !!value);
    assert(all[30].value.bytes <= 100_000, `${all[30].value.bytes} bytes`);
    assert(there.lastIndexOf(false) < there.indexOf(true), there.join());
    assert(there.filter(Boolean).length >= 9, there.join());
    assert.equal(all[30].value.rows, rows, "the files that go count, too");
    const [large, wide] = await run(["write", 90, "large", 200_000, limits], ["write", 91, "wide", 1_950_000, { bytes: 1e9, rows: 1000 }]);
    assert.deepEqual([large.value, wide.value], [false, false]);
    // Only few rows are left: the old ones stay, and the new one doesn't come.
    const used = all[30].value.rows, [tight, now] = await run(["write", 92, "tight", 9000, { bytes: 100_000, rows: used + 2 }], ["sums"]);
    assert(now.value.rows <= used + 2 && now.value.bytes <= 100_000, JSON.stringify([tight, now]));
    // What nobody has asked for in a month goes on the next day.
    const [, , later] = await run(["day", 32], ["write", 95, "new", 100, limits], ["sums"]);
    assert(later.value.bytes < 200, `${later.value.bytes} bytes`);
});

test("on Cloudflare, an object has the picture when the cache has nothing", async () => {
    const ask = async (path, more) => { const answer = await app.dispatchFetch("http://example.com/" + path, more); return { headers: answer.headers, data: Buffer.from(await answer.arrayBuffer()) }; }, log = async () => JSON.parse((await ask("log")).data), settled = () => new Promise(done => setTimeout(done, 2500));
    const first = await ask("picture?w=300");
    await settled();
    const small = await ask("picture?w=300");
    assert(small.data.length < first.data.length);
    await log();
    await ask("lose");
    const again = await ask("picture?w=300");
    assert(again.data.equals(small.data));
    assert.deepEqual([...again.headers.keys()].filter(name => name.includes("kotsubu")), []);
    assert.deepEqual(await log(), ["read"]);
    // Data centers nearby share files with each other, too, and each of them keeps what it gets.
    await ask("lose");
    await ask("elsewhere");
    const near = await ask("picture?w=300");
    assert(near.data.equals(small.data));
    await new Promise(done => setTimeout(done, 300));
    await ask("lose");
    await ask("alone");
    await log();
    assert((await ask("picture?w=300")).data.equals(small.data));
    assert.deepEqual(await log(), ["read"]);
});
