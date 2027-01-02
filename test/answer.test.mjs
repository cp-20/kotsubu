// Answers with pictures: what a cache has, what stays, and what the original says
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { answering } from "../dist/serve/answer.mjs";
import { memory } from "../dist/serve/memory.mjs";

const { version } = JSON.parse(readFileSync(new URL("../package.json", import.meta.url), "utf8"));
const text = new TextDecoder(), bytes = name => new TextEncoder().encode(name), DAY = 86400, WEEK = 7 * DAY;
/** Until everything has happened that needs no time */
const quiet = async () => { for (let i = 0; i < 4; i++) await new Promise(setImmediate); };

/** A website with one picture. Each conversion gives another file, so the tests see whether somebody has made it again. */
function website({ headers = { ETag: '"1"', "Cache-Control": "public, max-age=1000" }, run, provider, ...options } = {}) {
    const files = new Map(), log = [], works = [], errors = [], jobs = [], now = { status: 200, headers };
    const keep = {
        async get(key) { log.push("read"); const one = files.get(key); return one && new Response(one.data, { headers: one.headers }); },
        async set(key, response) { log.push("write"); files.set(key, { data: await response.arrayBuffer(), headers: [...response.headers] }); },
        async delete(key) { log.push("delete"); files.delete(key); },
    };
    let made = 0, lost = memory();
    const cache = { get: key => lost.get(key), set: async (key, one) => { if (one.body) log.push("put"); await lost.set(key, one); }, delete: key => lost.delete(key) };
    const answer = answering({ cache, keep, later: one => { works.push(one); }, async run(job) { if (job.task === "clean") return; log.push("make"); jobs.push(job); return run ? await run(job) : { data: bytes(`file ${++made}`), contentType: "image/webp" }; }, ...provider }, { onError: error => { errors.push(error.code ?? error.message); } });
    const open = async () => { log.push("source"); if (now.fails) throw new Error("no connection"); return new Response(now.status === 200 ? now.body ?? "a photo" : null, { status: now.status, headers: { "Content-Type": "image/jpeg", ...now.headers } }); };
    return {
        files, now, log, errors, jobs, works,
        /** What a visitor gets, and what happened before the answer and after it */
        async ask(sent = {}, others = {}, wait = true) {
            log.length = 0;
            const response = await answer(new Request("https://example.com/a", { headers: sent }), { open, key: "a", width: 100, format: "webp", ...options, ...others }), before = [...log];
            log.length = 0;
            if (wait) for (let one; one = works.shift();) await one;
            await quiet();
            assert.deepEqual([...response.headers.keys()].filter(name => /kotsubu-(?!error)/.test(name)), []);
            const some = log => log.filter(what => what !== "put").join();
            return { status: response.status, type: response.headers.get("Content-Type"), error: response.headers.get("X-Kotsubu-Error"), text: text.decode(await response.arrayBuffer()), says: response.headers.get("Cache-Control"), tag: response.headers.get("ETag"), puts: [...before, ...log].filter(what => what === "put").length, before: some(before), after: some(log), all: some([...before, ...log]) };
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
    const files = new Map, works = [], images = answering({ cache: memory(), keep: { get: async key => files.get(key)?.clone(), set: async (key, one) => { files.set(key, one); }, async delete() {} }, later: one => { works.push(one); }, run: async () => ({ data: new Uint8Array(3), contentType: "image/webp" }) }, {});
    const ask = () => images(new Request("https://example.com/a"), { key: "a", open: async () => { asked++; await slow; return new Response("a photo", { headers: { ETag: '"1"', "Content-Type": "image/jpeg" } }); }, format: "webp", cacheControl: "max-age=1000" });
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
    for (const more of [{}, { quality: 50 }, { width: 101 }, { effort: "small" }, { frame: 1 }, { format: "png" }]) await ask({}, more);
    assert.equal(files.size, 6);
    for (const key of files.keys()) assert(key.startsWith(`https://example.com/.kotsubu/${version}/`), key);
});

test("a store that is slow, broken or full changes nothing else", async () => {
    const wait = ms => new Promise(done => setTimeout(done, ms));
    for (const [what, store, most] of [["slow", { get: async () => { await wait(600); }, async set() {}, async delete() {} }, 400], ["silent", { get: () => new Promise(() => {}), set: () => new Promise(() => {}), async delete() {} }, 400], ["broken", { get() { throw new Error("a"); }, set() { throw new Error("b"); }, delete() { throw new Error("c"); } }, 200]]) {
        const cache = memory(), works = [], images = answering({ cache, keep: store, later: one => { works.push(one); }, run: async () => ({ data: new Uint8Array(3), contentType: "image/webp" }) }, {}), ask = () => images(new Request("https://example.com/a"), { key: "a", open: () => new Response("a photo", { headers: { "Content-Type": "image/jpeg" } }), format: "webp" }), began = Date.now();
        assert.equal((await ask()).status, 200, what);
        assert(Date.now() - began < most, `${what}: ${Date.now() - began} ms`);
        await quiet();
        await quiet();
        assert.equal((await ask()).status, 200);
    }
});

test("only the last file stays, and the cache only gets one", async () => {
    const file = (name, more) => ({ data: bytes(name), contentType: "image/avif", ...more });
    for (const [second, right] of [[() => file("sm"), "sm"], [() => file("larger"), "first"], [() => null, "first"]]) {
        const { ask, files, jobs } = website({ run: ({ hurry }) => hurry ? file("first", { rough: true }) : second() }), first = await ask();
        assert.deepEqual(only(first, "text", "before", "puts"), { text: "first", before: "read,source,make,make", puts: 1 });
        assert.deepEqual([[...files.values()].map(({ data }) => text.decode(data)), jobs.map(({ hurry }) => hurry), (await ask()).text], [[right], [true, false], right]);
    }
    // One that isn't rough is the last one.
    const { ask, files, jobs } = website({ run: () => file("first") });
    await ask();
    assert.deepEqual([files.size, jobs.length], [1, 1]);
});

test("without time for a smaller file, somebody looks again after ten minutes", async t => {
    t.mock.timers.enable({ apis: ["Date"] });
    let time = false;
    const { ask, jobs } = website({ run: ({ hurry }) => hurry ? { data: bytes("first"), contentType: "image/avif", rough: true } : time ? { data: bytes("sm"), contentType: "image/avif" } : undefined });
    assert.equal((await ask()).text, "first");
    t.mock.timers.tick(590_000);
    assert.deepEqual([(await ask()).text, jobs.length], ["first", 2]);
    time = true;
    t.mock.timers.tick(11_000);
    // This visitor still gets the first one, and doesn't wait.
    assert.deepEqual(only(await ask(), "text", "before"), { text: "first", before: "" });
    assert.deepEqual([(await ask()).text, jobs.length, jobs.at(-1).hurry], ["sm", 3, false]);
});

test("without later, everything is done before the answer, and nobody looks for a second file", async () => {
    const { ask, files, jobs, works } = website({ provider: { later: undefined }, run: () => ({ data: bytes("first"), contentType: "image/avif", rough: true }) });
    assert.deepEqual(only(await ask(), "text", "before", "after"), { text: "first", before: "read,source,make,write", after: "" });
    assert.deepEqual([files.size, jobs.length, works.length, (await ask()).before], [1, 1, 0, ""]);
});

test("a job opens the original as often as it likes, and nobody else does that without a reason", async () => {
    for (const [times, right] of [[0, 1], [1, 1], [3, 3]]) {
        const { ask, log } = website({ run: async ({ open }) => { for (let i = 0; i < times; i++) { const { body, size, type } = await open(); assert.deepEqual([await new Response(body).text(), size, type], ["a photo", 7, "image/jpeg"]); } return { data: bytes("first"), contentType: "image/webp" }; }, headers: { "Content-Length": "7" } });
        assert.equal((await ask()).all.split(",").filter(what => what === "source").length, right);
    }
    // Without an original, the job ends with an error, and the visitor gets what the website says.
    const { ask, now, errors } = website({ run: async ({ open }) => { await open(); assert.fail(); } });
    now.status = 403;
    assert.deepEqual([(await ask()).status, errors], [403, []]);
});

test("a job that fails gets a second chance, and then the picture stays as it is", async () => {
    let left;
    const { ask, errors, jobs, lose } = website({ run: async ({ open }) => { await (await open()).body.cancel(); if (left-- > 0) throw new Error("The connection is gone."); return { data: bytes("first"), contentType: "image/webp" }; } });
    left = 1;
    assert.deepEqual([(await ask()).text, errors, jobs.length], ["first", [], 2]);
    lose();
    left = 2;
    const { text, type, error, says, puts } = await ask({}, { key: "b" });
    assert.deepEqual([text, type, error, says, puts, errors], ["a photo", "image/jpeg", "CODEC_ERROR", "public, max-age=60", 0, ["The connection is gone."]]);
    // The cache knows that it has failed, so nobody tries it again at once.
    assert.deepEqual([(await ask({}, { key: "b" })).text, jobs.length], ["a photo", 4]);
});

test("without a key, nobody else gets the picture", async () => {
    const { ask, files } = website();
    for (const right of ["file 1", "file 2"]) assert.deepEqual(only(await ask({}, { key: undefined }), "text", "puts"), { text: right, puts: 0 });
    assert.equal(files.size, 0);
});

test("who only wants a smaller file of the same picture doesn't wait too long, and the others get the result", async t => {
    let ready;
    const { ask, works, errors } = website({ run: () => new Promise(done => { ready = () => done({ data: bytes("first"), contentType: "image/webp" }); }), headers: { "Content-Length": "7" } });
    t.mock.method(globalThis, "setTimeout", (f, ms, ...more) => { if (ms === 1000) queueMicrotask(() => f(...more)); return 0; });
    assert.deepEqual(only(await ask({}, { smaller: true }, false), "text", "error", "says"), { text: "a photo", error: "TOO_SLOW", says: "public, max-age=60" });
    ready();
    await Promise.all(works);
    assert.deepEqual([only(await ask(), "text", "says"), errors], [{ text: "first", says: "public, max-age=86400" }, []]);
    // Whoever has asked for a width gets it, however long it takes.
    const other = ask({}, { key: "b" }, false);
    for (let i = 0; i < 20; i++) await quiet();
    assert.equal(await Promise.race([other, "waits"]), "waits");
    ready();
    assert.deepEqual(only(await other, "text", "error"), { text: "first", error: null });
});

test("for an address, the source only says that it's the same", async t => {
    t.mock.timers.enable({ apis: ["Date"] });
    const seen = [], { ask } = website({ open: async headers => { seen.push(headers?.["If-None-Match"], headers?.["If-Modified-Since"]); return headers ? new Response(null, { status: 304 }) : new Response("a photo", { headers: { ETag: '"1"', "Last-Modified": "Sat, 02 Jan 2027 00:00:00 GMT", "Content-Type": "image/jpeg", "Cache-Control": "max-age=1000" } }); } });
    await ask();
    t.mock.timers.tick(1001_000);
    assert.equal((await ask()).all, "read");
    assert.deepEqual(seen, [undefined, undefined, '"1"', "Sat, 02 Jan 2027 00:00:00 GMT"]);
});
