// Whole websites whose pictures get smaller at the same addresses
import assert from "node:assert/strict";
import { cpSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, test } from "node:test";
import { fileURLToPath } from "node:url";
import { metadata } from "kotsubu";
import { folder, threads, website } from "kotsubu/nodejs";
import { memory } from "kotsubu/serve";
import sharp from "sharp";
import { bundle, worker } from "../scripts/workerd.mjs";

const here = name => fileURLToPath(new URL(name, import.meta.url)), all = "image/avif,image/webp,*/*", quiet = () => new Promise(setImmediate), text = new TextEncoder();
const noise = (w, h) => sharp(Buffer.from(Array.from({ length: 3 * w * h }, (_, i) => 128 + 90 * Math.sin(i / 997) + i * 7919 % 31)), { raw: { width: w, height: h, channels: 3 } });
const photo = await noise(900, 600).jpeg({ quality: 92 }).toBuffer(), wide = await noise(2600, 300).jpeg({ quality: 90 }).toBuffer();

/** A website whose answers a test can change, and a conversion that only counts */
function site(answer, { heavy, ...more } = {}) {
    const asked = [], log = [], errors = [], cache = memory();
    const images = website(async request => { asked.push(request); return await answer(request); }, { cache, onError: error => errors.push(error.code ?? error.message), heavy: heavy ?? (async () => { log.push("make"); return { data: text.encode(`small ${log.length}`), contentType: "image/avif" }; }), ...more });
    return { asked, log, errors, async ask(path = "a.jpg", headers = {}, method = "GET") { const found = await images(new Request("https://example.com/" + path, { method, headers: { Accept: all, ...headers } })); await quiet(); return { status: found.status, headers: found.headers, type: found.headers.get("Content-Type"), says: found.headers.get("Cache-Control"), tag: found.headers.get("ETag"), text: Buffer.from(await found.arrayBuffer()).toString("latin1") }; } };
}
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
    for (const path of ["", "a.webp", "a.avif", "a.heic", "a.svg", "a.html", "a.jpg/b", "jpg"]) same(await ask(path), "as it is");
    same(await ask("a.jpg", { Range: "bytes=0-5" }), "as it is");
    assert.equal(asked.at(-1).headers.get("Range"), "bytes=0-5");
    same(await ask("a.jpg", {}, "POST"), "as it is");
    assert.equal(log.length, 0);
    // A program that shows neither AVIF nor WebP. Caches in between have to know that others get something else.
    const old = await ask("a.jpg", { Accept: "*/*" });
    same(old, "as it is");
    assert.deepEqual([old.headers.get("Vary"), log.length], ["Accept", 0]);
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
    const slow = site(() => jpeg({ "Cache-Control": "max-age=9999" }), { patience: 20, heavy: () => new Promise(done => { go = () => done({ data: text.encode("small"), contentType: "image/avif" }); }) }), first = await slow.ask();
    assert.deepEqual([first.type, first.says, slow.errors], ["image/jpeg", "public, max-age=60", []]);
    go();
    for (let i = 0; i < 20; i++) await quiet();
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

test("with a store, nobody makes a picture again that the cache has lost, and the website still decides who sees it", async t => {
    const at = mkdtempSync(join(tmpdir(), "kotsubu-website-"));
    t.after(() => rmSync(at, { recursive: true, force: true }));
    let cache = memory(), now = () => jpeg();
    const lost = { match: key => cache.match(key), put: (key, one) => cache.put(key, one), delete: key => cache.delete(key) }, { ask, log } = site(() => now(), { cache: lost, store: folder(at) });
    // Files in a folder are written after the answer.
    const again = async () => { await new Promise(done => setTimeout(done, 150)); cache = memory(); return await ask(); };
    assert.equal((await ask()).text, "small 1");
    assert.deepEqual([(await again()).text, log.length], ["small 1", 1]);
    now = () => new Response("Who are you?", { status: 401 });
    assert.deepEqual([(await again()).status, (await ask()).text], [401, "Who are you?"]);
    now = () => jpeg({ "Cache-Control": "private" }, "only for friends");
    assert.equal((await again()).text, "only for friends");
    now = () => jpeg({ ETag: '"2"' });
    assert.equal((await again()).text, "small 2");
    assert.deepEqual([(await again()).text, log.length], ["small 2", 2]);
});

test("with a store on Cloudflare, an object has the picture when the cache has nothing", async t => {
    const at = mkdtempSync(join(tmpdir(), "kotsubu-website-"));
    cpSync(here("../dist"), join(at, "dist"), { recursive: true });
    writeFileSync(join(at, "worker.mjs"), `import { Images as Made, website } from "./dist/cloudflare.mjs";
let made = 0, lost = 0;
export class Images extends Made { convert(...all) { made++; return super.convert(...all); } }
const { default: own } = caches, match = own.match.bind(own), put = own.put.bind(own);
own.match = key => match(key + "?lost" + lost); own.put = (key, one) => put(key + "?lost" + lost, one);
const site = website(undefined, { store: true });
export default { fetch(request, env, context) { const { pathname } = new URL(request.url); if (pathname === "/made") return Response.json(made); if (pathname === "/lose") { lost++; return new Response(); } return site.fetch(request, env, context); } };`);
    let open = true;
    const app = worker(bundle(at, "worker.mjs"), { additionalUnboundDurableObjects: [{ className: "Images", useSQLite: true }], serviceBindings: { ASSETS: () => open ? new Response(photo, { headers: { "Content-Type": "image/jpeg", "Content-Length": photo.length, ETag: '"1"', "Cache-Control": "public, max-age=0, must-revalidate" } }) : new Response("Who are you?", { status: 401 }) } });
    t.after(async () => { await app.dispose(); rmSync(at, { recursive: true, force: true }); });
    const ask = async (path, headers = { Accept: all }) => { const answer = await app.dispatchFetch("https://example.com/" + path, { headers }); return { status: answer.status, type: answer.headers.get("Content-Type"), says: answer.headers.get("Cache-Control"), names: [...answer.headers.keys()].filter(name => name.includes("kotsubu")), data: Buffer.from(await answer.arrayBuffer()) }; }, made = async () => Number((await ask("made")).data);
    await ask("photo.jpg");
    // A smaller file can come after the first one.
    await new Promise(done => setTimeout(done, 2500));
    const last = await ask("photo.jpg"), before = await made();
    assert.equal(last.type, "image/avif");
    await ask("lose");
    const again = await ask("photo.jpg");
    assert(again.data.equals(last.data));
    assert.deepEqual([again.type, again.says, again.names, await made()], ["image/avif", "public, max-age=0, must-revalidate", [], before]);
    open = false;
    assert.equal((await ask("photo.jpg")).status, 401);
});

test("with real conversions, in Node.js and on Cloudflare", async t => {
    const files = { "/photo.jpg": photo, "/wide.jpg": wide }, origin = createServer((request, response) => { const data = files[request.url]; if (data) response.writeHead(200, { "Content-Type": "image/jpeg", "Content-Length": data.length, ETag: '"a"' }).end(data); else response.writeHead(404, { "Content-Type": "text/html" }).end("Not here."); });
    await new Promise(done => origin.listen(0, "127.0.0.1", done));
    const at = `http://127.0.0.1:${origin.address().port}`, folder = mkdtempSync(join(tmpdir(), "kotsubu-website-"));
    cpSync(here("../dist"), join(folder, "dist"), { recursive: true });
    // In front of a server somewhere else, as on a route of Cloudflare, and a Worker with static files
    writeFileSync(join(folder, "worker.mjs"), `import { website } from "./dist/cloudflare.mjs"; export { Images } from "./dist/cloudflare.mjs"; export default website();`);
    const main = bundle(folder, "worker.mjs"), objects = { additionalUnboundDurableObjects: [{ className: "Images", useSQLite: true }] }, outside = worker(main, { ...objects, outboundService: request => fetch(at + new URL(request.url).pathname, { headers: { Accept: "*/*" } }) }), inside = worker(main, { ...objects, serviceBindings: { ASSETS: request => fetch(at + new URL(request.url).pathname) } });
    t.after(async () => { await outside.dispose(); await inside.dispose(); origin.close(); rmSync(folder, { recursive: true, force: true }); });
    const node = website(request => fetch(at + new URL(request.url).pathname), { heavy: threads(1) });
    for (const [name, ask] of [["Node.js", (path, headers) => node(new Request("https://example.com" + path, { headers }))], ["another server", (path, headers) => outside.dispatchFetch("https://example.com" + path, { headers })], ["static files", (path, headers) => inside.dispatchFetch("https://example.com" + path, { headers })]]) {
        for (const [path, source, width] of [["/photo.jpg", photo, 900], ["/wide.jpg", wide, 2048]]) {
            const answer = await ask(path, { Accept: all }), data = Buffer.from(await answer.arrayBuffer()), about = await metadata(data);
            assert.deepEqual([answer.headers.get("Content-Type"), about.format, about.width], ["image/avif", "avif", width], name);
            assert(data.length < source.length / 2, `${name}: ${data.length} of ${source.length} bytes`);
        }
        const none = await ask("/none.jpg", { Accept: all });
        assert.deepEqual([none.status, await none.text()], [404, "Not here."], name);
    }
});
