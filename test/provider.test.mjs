// The provider of docs/provider.md, as it is there: another server does the work, and a bucket keeps the results.
import assert from "node:assert/strict";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { Readable } from "node:stream";
import { after, test } from "node:test";
import { fileURLToPath, pathToFileURL } from "node:url";
import { convert, Kotsubu, metadata } from "kotsubu";
import { movie, png } from "./inputs.mjs";

const folder = mkdtempSync(join(tmpdir(), "kotsubu-provider-")), [, code] = readFileSync(new URL("../docs/provider.md", import.meta.url), "utf8").match(/```js\n(\/\/ elsewhere\.mjs\n[^]*?)```/);
mkdirSync(join(folder, "node_modules"));
symlinkSync(fileURLToPath(new URL("..", import.meta.url)), join(folder, "node_modules/kotsubu"), "dir");
writeFileSync(join(folder, "elsewhere.mjs"), code);
const { elsewhere, work } = await import(pathToFileURL(join(folder, "elsewhere.mjs")));

const jobs = [], server = createServer(async (incoming, outgoing) => {
    try {
        jobs.push(JSON.parse(decodeURIComponent(incoming.headers["x-job"])).task);
        const answer = await work(new Request("http://localhost/", { method: "POST", headers: incoming.headers, body: Readable.toWeb(incoming), duplex: "half" }));
        outgoing.writeHead(answer.status, Object.fromEntries(answer.headers)).end(Buffer.from(await answer.arrayBuffer()));
    } catch { outgoing.writeHead(500).end(); }
});
await new Promise(done => server.listen(0, "127.0.0.1", done));
after(() => { server.close(); server.closeAllConnections(); rmSync(folder, { recursive: true, force: true }); });

/** What S3 and others have, in front of their own functions */
function bucket() {
    const all = new Map();
    return { all, async get(key) { const one = all.get(key); return one && new Response(one.data, { headers: one.headers }); }, async put(key, response) { all.set(key, { headers: [...response.headers], data: await response.arrayBuffer() }); }, async delete(key) { all.delete(key); } };
}
const address = `http://127.0.0.1:${server.address().port}/`, photo = png(300, 200), settled = () => new Promise(done => setTimeout(done, 100));
const ask = async (images, file = photo, name = "a.png") => { const answer = await images.fetch(new Request("https://example.com/" + name, { headers: { Accept: "image/webp" } }), { source: () => new Blob([file], { type: "image/png" }), width: 100 }); return { type: answer.headers.get("Content-Type"), error: answer.headers.get("X-Kotsubu-Error"), data: Buffer.from(await answer.arrayBuffer()) }; };

test("it's as short as it can be", () => assert(code.trim().split("\n").length <= 32));

test("another server makes the pictures, and the bucket has them after a restart", async () => {
    const files = bucket(), first = await ask(new Kotsubu(elsewhere(address, files)));
    assert.deepEqual([first.type, (await metadata(first.data)).width], ["image/webp", 100]);
    assert.deepEqual(first.data, Buffer.from((await convert(photo, { width: 100, accept: "image/webp", effort: "balanced" })).data));
    await settled();
    assert.deepEqual([jobs.splice(0), files.all.size], [["convert"], 1]);
    assert.deepEqual((await ask(new Kotsubu(elsewhere(address, files)))).data, first.data);
    assert.deepEqual(jobs, []);
});

test("all other work goes there, too", async () => {
    const images = new Kotsubu(elsewhere(address, bucket()));
    assert.deepEqual(Buffer.from((await images.convert(movie(), { width: 20 })).data), Buffer.from((await convert(movie(), { width: 20 })).data));
    assert.equal((await images.metadata(photo, { width: 30 })).width, 30);
    assert.match((await images.placeholder(photo)).dataURL, /^data:image\/webp/);
    assert.deepEqual(jobs.splice(0), ["convert", "metadata", "placeholder"]);
});

test("a picture that nobody can convert comes as it is, without what a camera has written", async () => {
    const broken = Buffer.from(photo).fill(7, 60, 200), errors = [], images = new Kotsubu(elsewhere(address, bucket()), { onError: error => errors.push(error.message) }), answer = await ask(images, broken, "b.png");
    assert.deepEqual([answer.type, answer.error, errors], ["image/png", "CODEC_ERROR", ["The other server says 500."]]);
    assert.equal(jobs.splice(0)[0], "convert");
});
