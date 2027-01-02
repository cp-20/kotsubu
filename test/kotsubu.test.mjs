// The class that everybody uses: where pictures come from, who may see them, and what is an error
import assert from "node:assert/strict";
import { mock, test } from "node:test";
import { kotsubuOf } from "../dist/serve/kotsubu.mjs";
import { memory } from "../dist/serve/memory.mjs";

const all = "image/avif,image/webp,*/*", quiet = async () => { for (let i = 0; i < 6; i++) await new Promise(setImmediate); }, text = new TextEncoder(), wrong = { code: "INVALID_OPTIONS" };
const jpg = { reads: "jpeg" }, webp = { writes: "webp" };
/** An entry without codecs */
const Kotsubu = kotsubuOf([jpg, webp], () => ({ convert: async (bytes, options) => ({ data: bytes, contentType: "image/webp", width: 7, options }), metadata: async bytes => ({ width: bytes.length }) }));

/** What a test needs to see: a provider that only counts, and a visitor */
function set({ heavy, provider, onError, waits = true, ...options } = {}, site) {
    const asked = [], log = [], errors = [], works = [];
    const images = new Kotsubu({
        later: work => { works.push(work); }, ...site && { async site(request) { asked.push(request); return await site(request); } },
        async run(job) { if (job.task === "clean") return; if (heavy) return await heavy(job); const { body } = await job.open(); await body?.cancel?.(); log.push(job); return { data: text.encode(`small ${log.length}`), contentType: "image/avif", width: 1 }; }, ...provider,
    }, { onError: onError ?? (error => errors.push(error.code ?? error.message)) });
    return { images, asked, log, errors, works, async ask(path = "a.jpg", headers = {}, method = "GET", more = {}) { const found = await images.fetch(new Request("https://example.com/" + path, { method, headers: { Accept: all, ...headers } }), { ...options, ...more }); if (waits) await Promise.all(works); await quiet(); return { status: found.status, headers: found.headers, type: found.headers.get("Content-Type"), says: found.headers.get("Cache-Control"), tag: found.headers.get("ETag"), text: Buffer.from(await found.arrayBuffer()).toString("latin1") }; } };
}
const site = (answer, options) => set(options, answer);
const jpeg = (headers = {}, body = "a large photo, much larger than the small one") => new Response(body, { headers: { "Content-Type": "image/jpeg", "Content-Length": body.length, ETag: '"1"', ...headers } });

test("a picture gets smaller at its address, and everything else that the website says stays", async () => {
    const { ask, log, asked } = site(() => jpeg({ "Cache-Control": "public, max-age=0, must-revalidate", "Access-Control-Allow-Origin": "*", "Last-Modified": "Sat, 02 Jan 2027 00:00:00 GMT", "Accept-Ranges": "bytes", Vary: "Origin", "X-Own": "a" }));
    const first = await ask();
    assert.deepEqual([first.status, first.type, first.text, first.says], [200, "image/avif", "small 1", "public, max-age=0, must-revalidate"]);
    assert.deepEqual(["Access-Control-Allow-Origin", "X-Own", "Vary", "Last-Modified", "Accept-Ranges", "Content-Length"].map(name => first.headers.get(name)), ["*", "a", "Origin, Accept", null, null, null]);
    assert.notEqual(first.tag, '"1"');
    // The next one gets it from the cache, but the website still says each time that there is a picture.
    assert.equal((await ask()).text, "small 1");
    assert.deepEqual([log.length, asked.length], [1, 2]);
    assert.equal((await ask("a.jpg", { "If-None-Match": first.tag })).status, 304);
    const head = await ask("a.jpg", {}, "HEAD");
    assert.deepEqual([head.status, head.type, head.text, head.tag], [200, "image/avif", "", first.tag]);
    // Another address is another picture, also with a query, and another format is another file.
    await ask("a.jpg?b");
    await ask("a.jpg", { Accept: "image/webp" });
    assert.equal(log.length, 3);
});

test("nobody calls an object early, because the picture is there already", async () => {
    let early = 0;
    const heavy = Object.assign(async () => ({ data: text.encode("small"), contentType: "image/avif", tag: "a" }), { soon() { early++; } }), { ask } = site(() => jpeg(), { heavy });
    assert.equal((await ask()).text, "small");
    assert.equal(early, 0);
});

test("a changed picture is new at once, and one that is gone is gone", async () => {
    let now = () => jpeg();
    const { ask, asked } = site(() => now());
    assert.equal((await ask()).text, "small 1");
    now = () => jpeg({ ETag: '"2"' });
    assert.equal((await ask()).text, "small 2");
    for (const status of [404, 401, 500, 302]) { now = () => new Response("no", { status, headers: { "X-Why": "a", ...status === 302 && { Location: "/b" } } }); const answer = await ask(); assert.deepEqual([answer.status, answer.text, answer.headers.get("X-Why")], [status, "no", "a"]); }
    // Some websites show a picture in place of a missing one.
    now = () => new Response("a picture that says that there is no picture", { status: 404, headers: { "Content-Type": "image/jpeg", ETag: '"1"' } });
    const answer = await ask();
    assert.deepEqual([answer.status, answer.text], [404, "a picture that says that there is no picture"]);
    now = () => jpeg({ ETag: '"2"', "Cache-Control": "no-cache" });
    const same = await ask();
    assert.deepEqual([same.text, same.says], ["small 2", "no-cache"]);
    // Otherwise, the address of a moved picture would stay the old one.
    for (const { redirect } of asked) assert.equal(redirect, "manual");
});

test("nobody gets a picture that only somebody else may see", async () => {
    // The website knows its friends by a cookie or a word, but doesn't say that in any header.
    for (const friend of [{ Cookie: "me=1" }, { Authorization: "Bearer a" }]) {
        const [[name]] = Object.entries(friend), { ask, log } = site(request => request.headers.has(name) ? jpeg({}, "only for friends") : new Response("Who are you?", { status: 401 }));
        for (let i = 0; i < 2; i++) {
            assert.deepEqual([(await ask("a.jpg", friend)).text, (await ask()).status], ["only for friends", 401]);
        }
        assert.equal(log.length, 0);
    }
    // Others get another picture there. Friends get what everybody gets, unless the website says that they differ.
    const two = more => site(request => request.headers.has("Cookie") ? jpeg({ ETag: '"friend"', ...more }, "a photo for friends, which is a large one") : jpeg(more));
    const says = two({ Vary: "Cookie" });
    assert.deepEqual([(await says.ask("a.jpg", { Cookie: "a" })).text, (await says.ask()).text, says.log.length], ["a photo for friends, which is a large one", "a large photo, much larger than the small one", 0]);
    const silent = two({});
    assert.deepEqual([(await silent.ask("a.jpg", { Cookie: "a" })).text, (await silent.ask()).text], ["small 1", "small 1"]);
    // The website never sees who asks for the picture that everybody gets.
    for (const { headers } of silent.asked) assert.deepEqual([headers.has("Cookie"), headers.get("Accept")], [false, "*/*"]);
});

test("everything else stays as it is", async () => {
    const same = (found, given) => assert.deepEqual([found.status, found.text, found.tag], [200, given, '"1"']);
    for (const headers of [{ "Cache-Control": "private" }, { "Cache-Control": "no-store" }, { "Cache-Control": "public, no-transform" }, { "Set-Cookie": "a=b" }, { Vary: "*" }, { "Content-Encoding": "identity" }, { "Content-Type": "image/webp" }, { "Content-Type": "image/svg+xml" }, { "Content-Type": "text/html" }]) {
        const { ask, log, asked } = site(() => jpeg(headers, "as it is"));
        same(await ask(), "as it is");
        assert.deepEqual([log.length, asked.length], [0, 1], JSON.stringify(headers));
    }
    const { ask, log, asked } = site(() => jpeg({}, "as it is"));
    for (const path of ["", "a.webp", "a.avif", "a.svg", "a.html", "a.jpg/b", "jpg"]) same(await ask(path), "as it is");
    same(await ask("a.jpg", { Range: "bytes=0-5" }), "as it is");
    assert.equal(asked.at(-1).headers.get("Range"), "bytes=0-5");
    same(await ask("a.jpg", {}, "POST"), "as it is");
    assert.equal(log.length, 0);
    // A program that shows neither AVIF nor WebP. Caches in between have to know that others get something else.
    const old = await ask("a.jpg", { Accept: "*/*" });
    same(old, "as it is");
    assert.deepEqual([old.headers.get("Vary"), log.length], ["Accept", 0]);
});

test("nothing but a picture is work for the provider", async () => {
    for (const [path, type, status] of [["", "text/html"], ["app.js", "text/javascript"], ["a.jpg", "text/html"], ["a.jpg", "image/jpeg", 404], ["a.jpg", "image/svg+xml"], ["a.svg", "image/svg+xml"], ["a.avif", "image/avif"]]) {
        const { ask } = set({ provider: { run() { assert.fail(`${path} with ${type}`); } } }, () => new Response("as it is", { status: status ?? 200, headers: { "Content-Type": type, ETag: '"1"' } }));
        for (const headers of [{}, { Cookie: "a=b" }]) assert.equal((await ask(path, headers)).text, "as it is");
    }
});

test("no file gets larger, and nobody tries that again", async () => {
    const { ask, log, errors } = site(() => jpeg({}, "tiny"));
    for (let i = 0; i < 3; i++) { const { text, type, tag, headers } = await ask(); assert.deepEqual([text, type, tag, headers.get("X-Kotsubu-Error"), headers.get("Vary")], ["tiny", "image/jpeg", '"1"', null, "Accept"]); }
    assert.deepEqual([log.length, errors], [1, []]);
});

test("a picture that can't be converted stays as it is, and a slow one comes as it is first", async () => {
    const broken = site(() => jpeg(), { heavy: async () => { throw Object.assign(new Error("a"), { code: "DECODE_FAILED" }); } }), answer = await broken.ask();
    assert.deepEqual([answer.status, answer.type, answer.tag, answer.headers.get("X-Kotsubu-Error"), broken.errors], [200, "image/jpeg", '"1"', "DECODE_FAILED", ["DECODE_FAILED"]]);
    let go;
    const slow = site(() => jpeg({ "Cache-Control": "max-age=9999" }), { waits: false, heavy: () => new Promise(done => { go = () => done({ data: text.encode("small"), contentType: "image/avif" }); }) }), timers = mock.method(globalThis, "setTimeout", (f, ms, ...more) => { if (ms === 1000) setImmediate(() => f(...more)); return 0; }), first = await slow.ask();
    timers.mock.restore();
    assert.deepEqual([first.type, first.says, slow.errors], ["image/jpeg", "public, max-age=60", []]);
    go();
    await Promise.all(slow.works);
    const next = await slow.ask();
    assert.deepEqual([next.text, next.says], ["small", "max-age=9999"]);
});

test("without anything that shows a change, a picture only stays for its time, or for two hours", async t => {
    t.mock.timers.enable({ apis: ["Date"] });
    for (const [says, seconds] of [[undefined, 7200], ["max-age=100", 100]]) {
        const { ask, log } = site(() => { const answer = jpeg(says && { "Cache-Control": says }); answer.headers.delete("ETag"); return answer; });
        await ask();
        t.mock.timers.tick((seconds - 1) * 1000);
        await ask();
        assert.equal(log.length, 1);
        t.mock.timers.tick(2000);
        assert.equal((await ask()).text, "small 2");
    }
    for (const [vary, made] of [["Accept-Language", 0], ["Accept, Origin,Accept-Encoding", 1]]) { const { ask, log } = site(() => { const answer = jpeg({ Vary: vary }); answer.headers.delete("ETag"); return answer; }); await ask(); assert.equal(log.length, made, vary); }
    const { ask, log } = site(() => { const answer = jpeg({ "Cache-Control": "max-age=0" }); answer.headers.delete("ETag"); return answer; });
    assert.deepEqual([(await ask()).type, log.length], ["image/jpeg", 0]);
});

test("origin is the same path somewhere else, and nobody hears there who asks", async t => {
    const seen = [];
    t.mock.method(globalThis, "fetch", async (address, more) => { seen.push([String(address), more]); return String(address).endsWith("none.jpg") ? new Response(null, { status: 404 }) : jpeg(); });
    for (const [origin, right] of [["https://other.example", "https://other.example/b/a%20b.jpg"], ["https://other.example/", "https://other.example/b/a%20b.jpg"], ["http://other.example:8/up", "http://other.example:8/up/b/a%20b.jpg"]]) {
        const { ask, log } = set({ origin });
        for (const headers of [{}, { Cookie: "a=b" }]) assert.deepEqual([(await ask("b/a b.jpg?w=5&x", headers)).text, log.length], ["small 1", 1]);
        assert.deepEqual(seen.splice(0), [[right, undefined]], origin);
        // A path can't lead to another website.
        for (const path of ["/evil.example/a.jpg", "@evil.example/a.jpg", "%2f%2fevil.example/a.jpg"]) { await ask(path); assert.equal(new URL(seen.at(-1)[0]).host, new URL(origin).host); }
        seen.length = 0;
    }
    const { ask } = set({ origin: "https://other.example" });
    assert.deepEqual([(await ask("none.jpg")).status, (await ask("a.jpg", {}, "POST")).status], [404, 405]);
    for (const origin of ["example.com", "ftp://example.com", "https://example.com?a", 1, ""]) await assert.rejects(ask("a.jpg", {}, "GET", { origin }), wrong);
});

test("source gives one original, and only runs again for who says who they are", async () => {
    let runs = 0;
    const { ask, log } = set({ source: () => { runs++; return { body: new Response("a photo that is large").body, size: 21, httpEtag: '"1"', httpMetadata: { contentType: "image/jpeg" } }; } });
    for (let i = 0; i < 3; i++) assert.equal((await ask()).text, "small 1");
    assert.deepEqual([runs, log.length], [1, 1]);
    for (let i = 1; i < 4; i++) {
        const { text, says } = await ask("a.jpg", { Cookie: "a=b" });
        assert.deepEqual([text, says, runs, log.length], ["small 2", "private, no-cache", 1 + i, 2]);
    }
    for (const nothing of [null, undefined]) assert.equal((await ask("b.jpg", {}, "GET", { source: () => nothing })).status, 404);
    await assert.rejects(ask("c.jpg", {}, "GET", { source: () => "https://example.com/a.jpg" }), wrong);
    await assert.rejects(ask("c.jpg", {}, "GET", { source: 1 }), wrong);
    await assert.rejects(ask("c.jpg", {}, "GET", { source: () => null, origin: "https://example.com" }), wrong);
});

test("one address with another picture for each visitor", async () => {
    const people = { ann: "the large photo of ann", bob: "the large photo of bob" }, who = { Cookie: name => "me=" + name, Authorization: name => "Bearer " + name };
    for (const [name, how] of Object.entries(who)) for (const tagged of [true, false]) {
        const { images, log, works } = set({ heavy: async ({ open }) => { const { body } = await open(); log.push(1); return { data: text.encode("small: " + await new Response(body).text()), contentType: "image/avif" }; } });
        const see = async me => { const request = new Request("https://example.com/me.jpg", { headers: { Accept: all, ...me && { [name]: how(me) } } }), answer = await images.fetch(request, { source: () => me ? new Response(people[me], { headers: { "Content-Type": "image/jpeg", ...tagged && { ETag: `"${me}"` } } }) : null }); await Promise.all(works); return answer.ok ? await answer.text() : answer.status; };
        for (const me of ["ann", "bob", undefined, "ann", "bob", undefined]) assert.equal(await see(me), me ? "small: " + people[me] : 404, `${name} ${me}`);
        // Without a tag, nobody can know if it's still the same one.
        assert.equal(log.length, tagged ? 2 : 4);
    }
    // What the original says about itself counts.
    for (const says of ["private, max-age=5", "no-store"]) { const { ask, log } = set({ source: () => jpeg({ "Cache-Control": says }) }); for (let i = 1; i < 3; i++) { const answer = await ask("a.jpg", { Cookie: "a" }); assert.deepEqual([answer.says, log.length], [says, i]); } }
});

test("one picture, where the provider works", async () => {
    const jobs = [], images = new Kotsubu({ async run(job) { jobs.push(job); return { data: text.encode("small"), contentType: "image/webp", width: 5, rough: true, tag: "a" }; } }), { convert } = images;
    assert.deepEqual(await convert(new Uint8Array(3), { width: 5 }), { data: text.encode("small"), contentType: "image/webp", width: 5 });
    await images.metadata(new Blob(["abc"], { type: "image/png" }), { width: 9 });
    assert.deepEqual(jobs.map(({ task, options, hurry }) => [task, options, hurry]), [["convert", { effort: "fast", width: 5 }, true], ["metadata", { width: 9 }, true]]);
    // Bytes can come twice, a stream can't.
    for (let i = 0; i < 2; i++) assert.deepEqual([(await jobs[0].open()).size, (await jobs[1].open()).size], [3, 3]);
    await convert(new Response("abc").body);
    await jobs[2].open();
    await assert.rejects(jobs[2].open(), { code: "INVALID_INPUT" });
    // Without a provider, it happens right here.
    assert.deepEqual([(await new Kotsubu().convert(text.encode("ab"), { width: 3 })).width, (await new Kotsubu().metadata(new Uint8Array(4))).width], [7, 4]);
});

test("the class has every function of the package, and warmUp() only where the work happens", async () => {
    const full = await import("kotsubu"), lite = await import("kotsubu/lite"), other = ["Kotsubu", "KotsubuError", "MAX_INPUT_BYTES", "accepted"];
    for (const entry of [full, lite]) { const images = new entry.Kotsubu(); for (const name of Object.keys(entry)) if (!other.includes(name)) assert.equal(typeof images[name], "function", name); await images.warmUp(); await assert.rejects(images.warmUp({ width: 5 }), wrong); }
    await assert.rejects(new full.Kotsubu({ async run() {} }).warmUp(), { ...wrong, message: /somewhere else/ });
});

test("what is wrong says what to do", async () => {
    const says = async work => { try { await work(); } catch (error) { assert.equal(error.code, "INVALID_OPTIONS", error.stack); return error.message; } assert.fail("no error"); }, request = new Request("https://example.com/a.jpg"), images = new Kotsubu(), source = () => null;
    assert.match(await says(() => images.fetch(request)), /origin or source/);
    // As Cloudflare, Bun and Deno call it with export default images
    class Server {}
    for (const more of [[{ ASSETS: {} }, {}], [{}, {}], [new Server()], [null], ["a"]]) assert.match(await says(() => images.fetch(request, ...more)), /Write export default \{ fetch: request => images\.fetch\(request\) \}/);
    assert.match(await says(() => images.fetch(request, { source, patience: 5 })), /patience is gone in 0\.21/);
    assert.match(await says(() => images.fetch(request, { source, accept: "a" })), /reads from the request/);
    assert.match(await says(() => images.fetch(request, { source, format: "auto" })), /Leave out the option format/);
    assert.match(await says(() => images.fetch(request, { source, widht: 5 })), /Did you mean width/);
    for (const widths of [[], 5, ["a"], [0]]) assert.match(await says(() => images.fetch(request, { source, widths })), /widths/);
    assert.match(await says(() => new Kotsubu(() => {})), /new Kotsubu\(cloudflare\(\)\)/);
    assert.match(await says(() => new Kotsubu({ heavy() {} })), /heavy is gone/);
    assert.match(await says(() => new Kotsubu({}, {})), /run/);
    assert.match(await says(() => new Kotsubu({ formats: [jpg] })), /kotsubu\/custom/);
    assert.match(await says(() => new Kotsubu({ run() {} }, null)), /options object/);
});

test("with formats of one's own, each one has its own", async () => {
    const Custom = kotsubuOf(undefined, parts => ({ convert: async () => ({ data: new Uint8Array(1), width: parts.length }) })), gif = { reads: "gif" }, few = new Custom({ formats: [gif, webp] }), run = job => few.run(job), many = new Custom({ run: job => many.run(job) }, { formats: [gif, { reads: "png" }, webp] });
    for (const order of [[few, many], [many, few]]) assert.deepEqual(await Promise.all(order.map(async one => (await one.convert(new Uint8Array(1))).width)), order[0] === few ? [2, 3] : [3, 2]);
    assert.equal((await new Custom({ run }, { formats: [webp] }).convert(new Uint8Array(1))).width, 2);
    for (const options of [undefined, {}, { formats: "jpeg" }]) assert.throws(() => new Custom(options), { ...wrong, message: /formats/ });
});

test("who shares a cache never gets the picture of somebody else", async t => {
    t.mock.method(globalThis, "fetch", async () => jpeg());
    const files = memory(), cache = { get: (...all) => files.get(...all), set: (...all) => files.set(...all), delete: (...all) => files.delete(...all) }, works = [], count = who => { let n = 0; return { cache, later: work => { works.push(work); }, run: async ({ open }) => { await open(); return { data: text.encode(`${who} ${++n}`), contentType: "image/webp" }; } }; };
    const Other = kotsubuOf([webp, jpg, { writes: "avif" }], () => ({})), ask = async (images, options) => { const answer = await images.fetch(new Request("https://example.com/a.jpg", { headers: { Accept: all } }), options); await Promise.all(works); return await answer.text(); };
    // Other formats give other files for the same browser.
    const one = new Kotsubu(count("one")), two = new Other(count("two")), source = () => jpeg();
    assert.deepEqual([await ask(one, { source }), await ask(one, { source }), await ask(two, { source })], ["one 1", "one 1", "two 1"]);
    // The same address is another picture if it's that of the original.
    assert.deepEqual([await ask(one, { origin: "https://example.com" }), await ask(one, { source })], ["one 2", "one 1"]);
    assert.equal(await ask(two, { source: "https://example.com/a.jpg" }), "two 2");
});
