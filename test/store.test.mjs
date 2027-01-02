// The places for files that stay: a folder, and the storage of an object of Cloudflare. answer.test.mjs has what happens with these files.
import assert from "node:assert/strict";
import { cpSync, existsSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, test } from "node:test";
import { fileURLToPath } from "node:url";
import sharp from "sharp";
import { folder } from "../dist/providers/node/folder.mjs";
import { bundle, worker } from "../scripts/workerd.mjs";

const here = name => fileURLToPath(new URL(name, import.meta.url));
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

test("files in a folder are still there in the next process", async () => {
    const at = join(room("kotsubu-folder-"), "a", "b"), put = (store, key, n, headers = {}) => store.set(key, new Response(new Uint8Array(n).fill(7), { headers: { "Content-Type": "image/webp", ...headers } })), size = async (store, key) => (await (await store.get(key))?.arrayBuffer())?.byteLength;
    assert.equal(await size(folder(at), "x"), undefined, "without a folder");
    await put(folder(at), "x\nä", 1000, { ETag: '"1"' });
    const found = await folder(at).get("x\nä");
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
    const at = room("kotsubu-folder-"), store = folder(at, { bytes: 20_000 }), put = (key, n = 3000) => store.set(key, new Response(new Uint8Array(n))), has = async key => !!await store.get(key), pause = () => new Promise(done => setTimeout(done, 15));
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
    assert.deepEqual(await log(), ["read", "make", "write"]);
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
    // This one had nothing, so it keeps what came.
    assert.deepEqual(await log(), ["read", "write"]);
    await ask("alone");
    assert((await ask("picture?w=300")).data.equals(small.data));
    assert.deepEqual(await log(), ["read"]);
    // Each file costs two rows. So one that isn't the smallest doesn't stay there.
    await ask("busy");
    await ask("picture?w=310");
    await settled();
    assert.deepEqual(await log(), ["read", "make"]);
    await ask("busy");
});
