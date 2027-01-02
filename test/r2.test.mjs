// Files of a bucket of R2 as originals, in workerd, and what happens if an original is only a part of a file
import assert from "node:assert/strict";
import { cpSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, test } from "node:test";
import { fileURLToPath } from "node:url";
import { metadata } from "kotsubu";
import sharp from "sharp";
import { bundle, worker } from "../scripts/workerd.mjs";

const folder = mkdtempSync(join(tmpdir(), "kotsubu-r2-")), photo = await sharp(Buffer.from(Array.from({ length: 3 * 300 * 200 }, (_, i) => 128 + 90 * Math.sin(i / 997) + i * 7919 % 31)), { raw: { width: 300, height: 200, channels: 3 } }).jpeg({ quality: 90 }).toBuffer();
cpSync(fileURLToPath(new URL("../dist", import.meta.url)), join(folder, "dist"), { recursive: true });
writeFileSync(join(folder, "worker.mjs"), `import { Kotsubu } from "./dist/worker.mjs"; import { cloudflare } from "./dist/cloudflare.mjs"; export { Images } from "./dist/cloudflare.mjs";
const images = new Kotsubu(cloudflare(), { onError() {} }), kinds = { all: undefined, same: { range: { offset: 0, length: ${photo.length} } }, more: { range: { length: 1e6 } }, suffix: { range: { suffix: 1e6 } }, first: { range: { length: 5000 } }, rest: { range: { offset: 9 } }, last: { range: { suffix: 5000 } } };
export default { async fetch(request, env) {
    const { pathname } = new URL(request.url), [, where, name] = pathname.split("/"), source = { bucket: () => env.BUCKET.get("photo.jpg", name === "headers" ? { range: request.headers } : kinds[name]), website: () => fetch(env.ORIGIN, request) }[where];
    try { return await images.fetch(request, { source, width: 100 }); } catch (error) { return new Response(error.message, { status: 500, headers: { "X-Code": error.code } }); }
} };`);
// A website that gives parts of its files, as most do
const origin = createServer(({ headers }, response) => {
    const end = Number(/bytes=0-(\d+)/.exec(headers.range)?.[1]), all = { "Content-Type": "image/jpeg", "Cache-Control": "public, max-age=1000", ETag: '"a"' };
    if (end) response.writeHead(206, { ...all, "Content-Length": end + 1, "Content-Range": `bytes 0-${end}/${photo.length}` }).end(photo.subarray(0, end + 1)); else response.writeHead(200, { ...all, "Content-Length": photo.length }).end(photo);
});
await new Promise(done => origin.listen(0, "127.0.0.1", done));
const app = worker(bundle(folder, "worker.mjs"), { r2Buckets: ["BUCKET"], bindings: { ORIGIN: `http://127.0.0.1:${origin.address().port}/` }, additionalUnboundDurableObjects: [{ className: "Images", useSQLite: true }] });
after(async () => { await app.dispose(); origin.close(); rmSync(folder, { recursive: true, force: true }); });
await (await app.getR2Bucket("BUCKET")).put("photo.jpg", photo, { httpMetadata: { contentType: "image/jpeg" } });
const ask = async (path, headers) => { const answer = await app.dispatchFetch("http://localhost/" + path, { headers: { Accept: "image/webp", ...headers } }); return { status: answer.status, code: answer.headers.get("X-Code"), type: answer.headers.get("Content-Type"), data: Buffer.from(await answer.arrayBuffer()) }; };

test("a whole file of R2 is an original, however somebody has asked for all of it", async () => {
    const first = await ask("bucket/all");
    assert.deepEqual([first.type, (await metadata(first.data)).width], ["image/webp", 100]);
    for (const name of ["same", "more", "suffix", "headers"]) assert((await ask("bucket/" + name)).data.equals(first.data), name);
});

test("a part of a file never becomes a picture", async () => {
    for (const name of ["first", "rest", "last"]) assert.deepEqual([(await ask("bucket/" + name)).status, (await ask("bucket/" + name)).code], [500, "INVALID_OPTIONS"], name);
});

test("whoever sends Range only breaks their own picture, and the next visitor gets all of it", async () => {
    for (const where of ["website/a", "bucket/headers?a"]) {
        const own = await ask(where, { Range: "bytes=0-5000" });
        assert.deepEqual([own.status, own.code], [500, "INVALID_OPTIONS"]);
        const next = await ask(where);
        assert.deepEqual([next.status, next.type], [200, "image/webp"]);
        assert(next.data.equals((await ask("bucket/all")).data), where);
        // With the picture in the cache, it's there for them, too.
        assert.equal((await ask(where, { Range: "bytes=0-5000" })).status, 200);
    }
});
