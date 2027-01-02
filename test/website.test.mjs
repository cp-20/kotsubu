// Whole websites whose pictures get smaller at the same addresses, with the providers. kotsubu.test.mjs has what happens with each answer.
import assert from "node:assert/strict";
import { cpSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, test } from "node:test";
import { fileURLToPath } from "node:url";
import { Kotsubu, metadata } from "kotsubu";
import { node } from "kotsubu/node";
import sharp from "sharp";
import { bundle, worker } from "../scripts/workerd.mjs";

const here = name => fileURLToPath(new URL(name, import.meta.url)), all = "image/avif,image/webp,*/*";
const noise = (w, h) => sharp(Buffer.from(Array.from({ length: 3 * w * h }, (_, i) => 128 + 90 * Math.sin(i / 997) + i * 7919 % 31)), { raw: { width: w, height: h, channels: 3 } });
const photo = await noise(900, 600).jpeg({ quality: 92 }).toBuffer(), wide = await noise(2600, 300).jpeg({ quality: 90 }).toBuffer();

const jpeg = (headers = {}, body = "a large photo, much larger than the small one") => new Response(body, { headers: { "Content-Type": "image/jpeg", "Content-Length": body.length, ETag: '"1"', ...headers } });

test("with a folder, nobody makes a picture again after a restart, and the website still decides who sees it", async t => {
    const at = mkdtempSync(join(tmpdir(), "kotsubu-website-"));
    t.after(() => rmSync(at, { recursive: true, force: true }));
    let now = () => jpeg(), images;
    const log = [], text = new TextEncoder();
    /** Another process with the same folder */
    const start = () => { images = new Kotsubu({ ...node({ keep: at }), site: async () => now(), async run({ task, open }) { if (task === "clean") return; await (await open()).body.cancel(); log.push("make"); return { data: text.encode(`small ${log.length}`), contentType: "image/avif" }; } }); };
    const ask = async () => { const answer = await images.fetch(new Request("https://example.com/a.jpg", { headers: { Accept: all } })); return { status: answer.status, text: await answer.text() }; };
    // Files in a folder are written after the answer.
    const again = async () => { await new Promise(done => setTimeout(done, 150)); start(); return await ask(); };
    start();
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

test("with keep on Cloudflare, an object has the picture when the cache has nothing", async t => {
    const at = mkdtempSync(join(tmpdir(), "kotsubu-website-"));
    cpSync(here("../dist"), join(at, "dist"), { recursive: true });
    writeFileSync(join(at, "worker.mjs"), `import { cloudflare, Images as Made } from "./dist/cloudflare.mjs"; import { Kotsubu } from "./dist/worker.mjs";
let made = 0, lost = 0;
export class Images extends Made { convert(...all) { made++; return super.convert(...all); } }
const { default: own } = caches, match = own.match.bind(own), put = own.put.bind(own);
own.match = key => match(key + "?lost" + lost); own.put = (key, one) => put(key + "?lost" + lost, one);
const images = new Kotsubu(cloudflare({ keep: true }));
export default { fetch(request) { const { pathname } = new URL(request.url); if (pathname === "/made") return Response.json(made); if (pathname === "/lose") { lost++; return new Response(); } return images.fetch(request); } };`);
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
    writeFileSync(join(folder, "worker.mjs"), `import { cloudflare } from "./dist/cloudflare.mjs"; import { Kotsubu } from "./dist/worker.mjs"; export { Images } from "./dist/cloudflare.mjs"; const images = new Kotsubu(cloudflare()); export default { fetch: request => images.fetch(request) };`);
    const main = bundle(folder, "worker.mjs"), objects = { additionalUnboundDurableObjects: [{ className: "Images", useSQLite: true }] }, outside = worker(main, { ...objects, outboundService: request => fetch(at + new URL(request.url).pathname, { headers: { Accept: "*/*" } }) }), inside = worker(main, { ...objects, serviceBindings: { ASSETS: request => fetch(at + new URL(request.url).pathname) } });
    t.after(async () => { await outside.dispose(); await inside.dispose(); origin.close(); rmSync(folder, { recursive: true, force: true }); });
    const images = new Kotsubu({ ...node(), site: request => fetch(at + new URL(request.url).pathname) });
    for (const [name, ask] of [["Node.js", (path, headers) => images.fetch(new Request("https://example.com" + path, { headers }))], ["another server", (path, headers) => outside.dispatchFetch("https://example.com" + path, { headers })], ["static files", (path, headers) => inside.dispatchFetch("https://example.com" + path, { headers })]]) {
        for (const [path, source, width] of [["/photo.jpg", photo, 900], ["/wide.jpg", wide, 2048]]) {
            const answer = await ask(path, { Accept: all }), data = Buffer.from(await answer.arrayBuffer()), about = await metadata(data);
            assert.deepEqual([answer.headers.get("Content-Type"), about.format, about.width], ["image/avif", "avif", width], name);
            assert(data.length < source.length / 2, `${name}: ${data.length} of ${source.length} bytes`);
        }
        const none = await ask("/none.jpg", { Accept: all });
        assert.deepEqual([none.status, await none.text()], [404, "Not here."], name);
    }
});
