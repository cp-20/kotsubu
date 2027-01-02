// The address /_next/image with vinext and OpenNext. scripts/test-sites.mjs tries the real ones.
import assert from "node:assert/strict";
import { cpSync, mkdtempSync, rmSync } from "node:fs";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, test } from "node:test";
import { setTimeout as sleep } from "node:timers/promises";
import { fileURLToPath } from "node:url";
import { convert, metadata } from "kotsubu";
import sharp from "sharp";
import { bundle, worker } from "../scripts/workerd.mjs";

const here = name => fileURLToPath(new URL(name, import.meta.url)), folder = mkdtempSync(join(tmpdir(), "kotsubu-next-"));
cpSync(here("../dist"), join(folder, "dist"), { recursive: true });
cpSync(here("next"), folder, { recursive: true });
const [W, H] = [600, 400], photo = await sharp(Buffer.alloc(3 * W * H).map((_, i) => 128 + 100 * Math.sin(i / 997) + i * 7919 % 31), { raw: { width: W, height: H, channels: 3 } }).jpeg({ quality: 92 }).toBuffer();
const film = await sharp(Buffer.alloc(3 * 60 * 200).map((_, i) => (i * 37) % 251), { raw: { width: 60, height: 200, channels: 3, pageHeight: 50 } }).gif({ delay: 100 }).toBuffer();
const svg = Buffer.from('<svg xmlns="http://www.w3.org/2000/svg" width="9" height="9"/>');
const files = { "photo.jpg": ["image/jpeg", photo], "secret.jpg": ["image/jpeg", photo], "film.gif": ["image/gif", film], "a.svg": ["image/svg+xml", svg], "broken.png": ["image/png", Buffer.from("\x89PNG\r\n\x1a\nno", "latin1")], "page.html": ["text/html", Buffer.from("<b>")] };
const origin = createServer((request, response) => {
    const [type, data] = files[request.url.slice(1)] ?? [];
    if (data) response.writeHead(200, { "Content-Type": type, "Content-Length": data.length }).end(data); else response.writeHead(404).end("Not here.");
});
await new Promise(done => origin.listen(0, "127.0.0.1", done));
const app = worker(bundle(folder, "worker.mjs"), { bindings: { ORIGIN: `http://127.0.0.1:${origin.address().port}/` }, additionalUnboundDurableObjects: [{ className: "Images", useSQLite: true }] });
after(async () => { await app.dispose(); origin.close(); rmSync(folder, { recursive: true, force: true }); });

const all = "image/avif,image/webp,*/*";
async function ask(path, headers = { Accept: all }, method = "GET") {
    const answer = await app.dispatchFetch("http://localhost/" + path, { method, headers });
    return { status: answer.status, headers: answer.headers, type: answer.headers.get("Content-Type"), data: Buffer.from(await answer.arrayBuffer()) };
}
const picture = (site, url, more = "&w=300&q=75") => `${site}/_next/image?url=${url}${more}`;

for (const [name, usual] of [["vinext", {}], ["opennext", { effort: "balanced", quality: 60 }]]) test(`pictures of ${name}`, async t => {
    const ours = async (options, source = photo) => Buffer.from((await convert(source, { effort: "balanced", width: 300, ...options, ...usual })).data);
    await t.test("each browser gets its format, and 75 is what nobody has chosen", async () => {
        for (const [accept, format] of [["image/webp,*/*", "webp"], ["*/*", "jpeg"]]) {
            const answer = await ask(picture(name, "photo.jpg"), { Accept: accept });
            assert.deepEqual([answer.status, answer.type, answer.headers.get("Vary")], [200, "image/" + format, "Accept"]);
            assert.deepEqual(answer.data, await ours({ accept, effort: "small" }));
            assert.equal(answer.headers.get("Cache-Control"), "public, max-age=14400");
        }
        const answer = await ask(picture(name, "photo.jpg", "&w=300&q=40"), { Accept: "image/webp" });
        assert.deepEqual(answer.data, Buffer.from((await convert(photo, { width: 300, effort: "small", ...usual, accept: "image/webp", quality: 40 })).data));
        assert.equal((await metadata((await ask(picture(name, "photo.jpg"))).data)).format, "avif");
        assert.equal((await metadata((await ask(picture(name, "film.gif", "&w=48&q=75"))).data)).frames, 4);
    });
    await t.test("the second visitor gets a file from the cache, and a browser that has it 304", async () => {
        const path = picture(name, "photo.jpg", "&w=200&q=75"), headers = { Accept: "image/webp" }, count = async () => JSON.parse((await ask("asked")).data)[name], first = await ask(path, headers);
        await sleep(200);
        const before = await count(), second = await ask(path, headers), tag = first.headers.get("ETag");
        assert.deepEqual(second.data, first.data);
        // vinext can have a middleware that says who may see a picture, so it always gets asked. Nobody reads the file then.
        assert.equal(await count() - before, name === "vinext" ? 1 : 0);
        for (const more of [{ "If-None-Match": tag }, { "If-None-Match": tag, Range: "bytes=0-5" }]) assert.equal((await ask(path, { ...headers, ...more })).status, 304);
        const head = await ask(path, headers, "HEAD");
        assert.deepEqual([head.status, head.type, head.data.length, head.headers.get("ETag")], [200, "image/webp", 0, tag]);
        assert.deepEqual((await ask(path, { ...headers, "If-None-Match": '"old"' })).data, first.data);
    });
    await t.test("what isn't a picture of pixels comes from the website", async () => {
        const drawing = await ask(picture(name, "a.svg"));
        assert.deepEqual([drawing.status, drawing.type, drawing.data], [200, "image/svg+xml", svg]);
        const wrong = await ask(`${name}/_next/image?w=300&q=75`);
        assert.deepEqual([wrong.status, String(wrong.data), wrong.headers.get("X-Why")], [400, '"url" parameter is required', "url"]);
        assert.deepEqual([(await ask(picture(name, "none.jpg"))).status, String((await ask(picture(name, "none.jpg"))).data)], [404, "Not here."]);
        const broken = await ask(picture(name, "broken.png"));
        assert.deepEqual([broken.status, broken.type, broken.data, broken.headers.get("X-Kotsubu-Error")], [200, "image/png", files["broken.png"][1], "DECODE_FAILED"]);
    });
    await t.test("all other addresses stay as they are", async () => {
        const page = JSON.parse((await ask(name + "/images/_next/imagery", { "If-None-Match": '"a"' }, "POST")).data);
        assert.deepEqual(page, { images: null, method: "POST", tag: '"a"' });
        assert.equal(String((await ask("test")).data), "staysstays");
    });
});

test("the bytes of a source don't go through code in the Worker, which would take most of its time", async () => {
    const before = JSON.parse((await ask("seen")).data);
    for (const site of ["vinext", "opennext"]) for (const width of [110, 120]) assert.equal((await ask(picture(site, "photo.jpg", `&w=${width}&q=75`))).type, "image/avif");
    const after = JSON.parse((await ask("seen")).data), bytes = after.vinext - before.vinext;
    assert.deepEqual([bytes < 200, after.opennext], [true, 0], `vinext read ${bytes} bytes of 2 × ${photo.length}, and OpenNext got ${after.opennext} other streams`);
});

test("with vinext, too, a smaller file comes ten minutes later", async () => {
    await ask("busy");
    const path = picture("plain", "photo.jpg", "&w=310&q=75"), refused = async () => JSON.parse((await ask("seen")).data).refused, before = await refused(), first = await ask(path);
    // Somebody has asked for the second file, and there was no time for it. The clock only moves after that.
    for (let left = 100; await refused() === before; left--) { assert(left, "Nobody has asked for the second file."); await sleep(50); }
    await sleep(200);
    assert.equal((await ask(path)).headers.get("ETag"), first.headers.get("ETag"));
    await ask("later");
    assert.equal((await ask(path)).headers.get("ETag"), first.headers.get("ETag"));
    for (let left = 200; left; left--) {
        const next = await ask(path);
        if (next.headers.get("ETag") !== first.headers.get("ETag")) { assert(next.data.length < first.data.length); return; }
        // On a slow computer, the first file can have come into the cache after the clock moved. Then its ten minutes only begin there.
        if (left % 50 === 1) await ask("later");
        await sleep(100);
    }
    assert.fail("There is no smaller file after 20 s.");
});

test("vinext still decides who may see a picture", async () => {
    const path = picture("vinext", "secret.jpg");
    assert.equal((await ask(path, { Accept: all, Cookie: "me=1" })).status, 200);
    await sleep(200);
    const answer = await ask(path);
    assert.deepEqual([answer.status, String(answer.data)], [401, "Who are you?"]);
});
