// Sources that are read while they come: what src/engine/arriving.mjs promises to those who read them, and how instances are lent for that time
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { arrival } from "../dist/engine/arriving.mjs";
import { counted, readInput, several } from "../dist/engine/input.mjs";
import { modules } from "../dist/engine/modules.mjs";
import all from "../dist/parts/node/all.mjs";
import { Kotsubu, MAX_INPUT_BYTES, convert, optimize } from "kotsubu";
import { node } from "kotsubu/node";
import sharp from "sharp";

const { convert: inThreads } = new Kotsubu(node());
const { follow, open } = arrival(), file = Uint8Array.from({ length: 3 << 20 }, (_, i) => i * 7 % 251), opens = (_, size) => size >= 1 << 20 && open;
/** A stream with pieces of this size, and what happened to it */
function stream(size, { breaks = Infinity } = {}) {
    const seen = { given: 0, cancelled: undefined };
    return [new ReadableStream({
        pull(c) {
            if (seen.given >= breaks) return c.error(new Error("transport"));
            if (seen.given >= file.length) return c.close();
            c.enqueue(file.slice(seen.given, seen.given += size));
        },
        cancel(reason) { seen.cancelled = reason ?? "no reason"; },
    }, { highWaterMark: 0 }), seen];
}

test("whoever is done early leaves the rest where it is", async () => {
    const [body, seen] = stream(1 << 16), source = await readInput(body, { opens, size: file.length });
    let ends = 0;
    assert.equal(source.head.length, 1 << 16);
    assert.equal(await follow(source, { take: () => source.used > 1 << 18 ? "enough" : undefined, end: () => ends++ }), "enough");
    await new Promise(setImmediate);
    assert.deepEqual([ends, seen.given, seen.cancelled, body.locked], [1, 5 << 16, "no reason", false]);
});

test("an error of the stream or of the work ends both", async () => {
    for (const [breaks, take, message] of [[2 << 20, () => {}, "transport"], [Infinity, () => { throw new Error("trap"); }, "trap"], [Infinity, () => {}, "waits for more than the whole source"]]) {
        const [body, seen] = stream(1 << 16, { breaks }), source = await readInput(body, { opens });
        let ends = 0;
        await assert.rejects(follow(source, { take, end: () => ends++ }), error => error.message.includes(message));
        await new Promise(setImmediate);
        assert.deepEqual([ends, body.locked], [1, false], message);
        if (message === "trap") assert(seen.cancelled);
    }
});

test("small files, other bytes and those that nobody can begin with come as before", async () => {
    const small = new Response(file.slice(0, 1 << 19)).body;
    assert(await readInput(small, { opens }) instanceof Uint8Array);
    assert.equal(await readInput(file, { opens }), file);
    let asked = 0;
    const data = await readInput(stream(1 << 16)[0], { opens: (start, size) => { asked++; assert.equal(start.length, size); return false; } });
    // From 256 KiB on, and not any more after 1 MiB
    assert.deepEqual([Buffer.from(data).equals(file), asked], [true, 13]);
});

// Nothing else would notice if a part forgot one of these: its files would only wait for their last byte again, and become the same pictures.
test("each format that becomes a picture while it comes says all that it has to", () => {
    const early = all.filter(part => part.arrives);
    assert.deepEqual(early.map(part => part.reads).sort(), ["gif", "jpeg"]);
    for (const { reads, arrives: { alone = false, whole = () => {}, ...rest } } of early) {
        const { least, most = 1 << 25, ...others } = rest;
        assert(least >= 1 << 18 && least <= 1 << 20, reads);
        assert(most >= 1 << 25, reads);
        assert.equal(typeof alone, "boolean");
        assert.deepEqual(Object.entries({ whole, ...others }).map(([name, value]) => [name, typeof value]).sort(), ["fits", "follow", "needs", "open", "start", "whole"].map(name => [name, "function"]), reads);
    }
    // The parts for Workers import WebAssembly, so Node.js can't look into them.
    for (const { reads, arrives } of all.filter(part => typeof part.reads === "string"))
        assert.equal(new RegExp(`arrives: ${reads}, `).test(readFileSync(new URL(`../dist/parts/read-${reads}.mjs`, import.meta.url), "utf8")), !!arrives, reads);
});

test("everybody sees whether somebody else converts something, but not for ever", async t => {
    t.mock.timers.enable({ apis: ["Date"] });
    let end;
    const first = counted(() => new Promise(done => { end = done; }));
    assert.equal(several(), false);
    await assert.rejects(counted(async () => { assert.equal(several(), true); throw new Error("no"); }), { message: "no" });
    assert.equal(several(), false);
    // As if its request had ended
    counted(() => new Promise(() => {}));
    assert.equal(several(), true);
    t.mock.timers.tick(11_000);
    counted(() => assert.equal(several(), false));
    end();
    await first;
});

test("nobody else gets an instance that somebody waits with", async () => {
    let made = 0;
    const pool = modules({ core: () => ({ id: ++made, HEAPU8: new Uint8Array(8), _exhausted: () => 0, _try_again() {} }) }), now = () => pool.use(["core"], ({ core }) => core.id);
    assert.equal(await now(), 1);
    let go;
    const held = pool.hold(["core"], async ({ core }) => { await new Promise(f => { go = f; }); return core.id; });
    assert.deepEqual([await now(), await now()], [2, 2]);
    go();
    // There is another one already, so this one goes.
    assert.deepEqual([await held, await now()], [1, 2]);
    // It comes back if nobody has needed one.
    assert.deepEqual([await pool.hold(["core"], async ({ core }) => core.id), await now(), made], [2, 2, 2]);
    // After an error, its memory is in an unknown state.
    await assert.rejects(pool.hold(["core"], async () => { throw new Error("trap"); }));
    assert.equal(await now(), 3);
    // One that has become large stays where it is.
    let others = 0;
    const large = { id: 9, HEAPU8: new Uint8Array(9 << 20), _exhausted: () => 0 }, more = modules({ core: () => others++ ? { ...large, HEAPU8: new Uint8Array(8) } : large });
    await more.use(["core"], () => {});
    assert.notEqual(await more.hold(["core"], async ({ core }) => core), large);
    assert.equal(await more.use(["core"], ({ core }) => core), large);
    // A request that has ended never comes back.
    pool.hold(["core"], () => new Promise(() => {}));
    await new Promise(setImmediate);
    assert.equal(await now(), 4);
});

test("only a few wait with an instance, and most of them only for large sources", async t => {
    t.mock.timers.enable({ apis: ["Date"] });
    let made = 0;
    const pool = modules({ core: () => ({ id: ++made, HEAPU8: new Uint8Array(8), _exhausted: () => 0 }) }), ends = [], hold = size => pool.hold(["core"], ({ core }, moves) => new Promise(f => ends.push([f, moves, core.id])), { size }), now = () => new Promise(setImmediate), large = 9 << 20;
    const first = hold(2 << 20);
    await now();
    assert.equal(await hold(1 << 20), undefined, "a small one next to another one");
    assert.equal(await pool.hold(["core"], () => assert.fail(), { size: 1 << 20, others: true }), undefined, "or if somebody else converts something");
    for (let i = 0; i < 3; i++) hold(large);
    await now();
    assert.deepEqual([ends.length, await hold(large)], [4, undefined], "only four");
    // They come back for the next ones.
    for (const [end] of ends.splice(0)) end("done");
    assert.equal(await first, "done");
    for (let i = 0; i < 4; i++) hold(large);
    await now();
    assert.deepEqual([ends.map(([, , id]) => id).sort(), made], [[1, 2, 3, 4], 4]);
    // Nothing has come for a long time, except for the last one.
    t.mock.timers.tick(9000);
    ends[3][1]();
    t.mock.timers.tick(2000);
    for (let i = 0; i < 4; i++) hold(large);
    await now();
    assert.equal(ends.length, 4 + 3);
});

test("who can't do without an instance waits for a place, but not for one that has ended", async t => {
    const pool = modules({ core: () => ({ HEAPU8: new Uint8Array(8), _exhausted: () => 0 }) }), ends = [], size = 40 << 20, hold = waits => pool.hold(["core"], () => new Promise(f => ends.push(f)), { size, waits }), wait = () => new Promise(f => setTimeout(f, 60));
    const all = [1, 2, 3, 4, 5, 6].map(hold);
    await wait();
    assert.equal(ends.length, 4);
    ends[0]();
    await wait();
    assert.equal(ends.length, 5);
    const now = Date.now();
    t.mock.method(Date, "now", () => now + 11_000);
    await wait();
    assert.equal(ends.length, 6);
    for (const end of ends) end();
    await Promise.all(all);
});

test("only one that needs much memory waits with an instance, and it can come back larger than others", async () => {
    let made = 0;
    const pool = modules({ core: () => ({ id: ++made, HEAPU8: new Uint8Array(20 << 20), _exhausted: () => 0 }) }), now = () => pool.use(["core"], ({ core }) => core.id), ends = [];
    assert.equal(await now(), 1);
    const hold = alone => pool.hold(["core"], ({ core }) => new Promise(f => ends.push(() => f(core.id))), { size: 6 << 20, alone }), first = hold(true);
    await new Promise(setImmediate);
    assert.equal(await hold(true), undefined);
    const other = hold(false);
    await new Promise(setImmediate);
    for (const end of ends) end();
    assert.deepEqual([await first, await other, await now(), made], [1, 2, 1, 2]);
});

// A picture behind comments with many bytes
const behind = (file, bytes) => Buffer.concat([file.subarray(0, 2), ...Array(Math.ceil(bytes / 65537)).fill(Buffer.concat([Buffer.from([255, 254, 255, 255]), Buffer.alloc(65533, 7)])), file.subarray(2)]);
test("JPEG files can have more than 32 MiB, and others can't", async () => {
    const width = 6000, height = 4500, pixels = Buffer.alloc(3 * width * height, Buffer.alloc(1_000_003).map((_, i) => i * i % 251)), raw = sharp(pixels, { raw: { width, height, channels: 3 } }), options = { width: 200, format: "avif" };
    const [usual, progressive, small] = await Promise.all([raw.clone().jpeg({ quality: 99 }), raw.clone().jpeg({ quality: 99, progressive: true }), raw.clone().resize(300).jpeg()].map(one => one.toBuffer()));
    assert(Math.min(usual.length, progressive.length) > MAX_INPUT_BYTES + (1 << 20), `${usual.length}`);
    const inParts = file => new ReadableStream({ start(c) { for (let i = 0; i < file.length; i += 1 << 20) c.enqueue(new Uint8Array(file.subarray(i, i + (1 << 20)))); c.close(); } });
    const made = await convert(usual, options), refused = { code: "LIMIT_EXCEEDED" };
    assert.deepEqual([made.width, made.height, made.format], [200, 150, "avif"]);
    for (const input of [inParts(usual), new Uint8Array(usual).buffer, new Blob([usual]), new Response(usual).body]) assert(Buffer.from(made.data).equals((await convert(input, options)).data));
    for (const input of [usual, inParts(usual), new Blob([usual])]) assert(Buffer.from(made.data).equals((await inThreads(input, options)).data));
    for (const file of [progressive, Buffer.concat([Buffer.from("GIF89a"), Buffer.alloc(33 << 20)]), behind(small, 40 << 20), behind(small, 257 << 20)]) for (const input of [file, inParts(file), new Blob([file])]) await assert.rejects(convert(input, options), refused);
    for (const input of [progressive, inParts(progressive), new Blob([progressive])]) await assert.rejects(inThreads(input, options), refused);
    // With so many pixels, this could be a page with text until 13 MiB are there, if nobody says how many will come.
    const gray = await sharp(Buffer.alloc(13_000 * 8600, Buffer.alloc(1_000_003).map((_, i) => 100 + i * i % 61)), { raw: { width: 13_000, height: 8600, channels: 1 } }).jpeg({ quality: 92 }).toBuffer(), [one, two] = await Promise.all([gray, inParts(gray)].map(input => convert(input, { width: 1600, format: "webp" })));
    assert(gray.length > MAX_INPUT_BYTES && Buffer.from(one.data).equals(two.data), `${gray.length}`);
    // A small result becomes a WebP file, whatever the browser can show.
    const [tiny, same] = await Promise.all([usual, inParts(usual)].map(input => convert(input, { width: 30, accept: ["avif", "webp"] })));
    assert.equal(tiny.format, "webp");
    assert(Buffer.from(tiny.data).equals(same.data));
    // Everything else needs all bytes at once.
    for (const input of [usual, inParts(usual), new Blob([usual])]) await assert.rejects(optimize(input), refused);
});

test("a large JPEG file is the same picture, whatever the pieces are, and also if it has to wait for all of its bytes", async t => {
    const w = 1400, h = 1000, noise = Buffer.alloc(3 * w * h).map((_, i) => 128 + 90 * Math.sin(i / 997) + i * 7919 % 61), raw = sharp(noise, { raw: { width: w, height: h, channels: 3 } });
    const [usual, progressive] = await Promise.all([{}, { progressive: true }].map(more => raw.clone().jpeg({ quality: 96, ...more }).toBuffer())), damaged = Buffer.from(usual);
    assert(usual.length > 1 << 20 && progressive.length > 1 << 20);
    damaged.fill(0xff, 700000, 700100);
    // Something else behind the picture, as some phones have it, and a file that ends too early
    const files = { usual, progressive, damaged, longer: Buffer.concat([usual, noise.subarray(0, 300000)]), shorter: usual.subarray(0, 1200000) };
    const { arrives } = all.find(part => part.reads === "jpeg"), { start } = arrives;
    let begun;
    t.after(() => { arrives.start = start; });
    arrives.start = (...given) => { const machine = start(...given); if (machine) begun++; return machine; };
    for (const [name, data] of Object.entries(files)) for (const options of [{ width: 300, format: "webp" }, { width: 200, height: 300, fit: "cover", format: "jpeg" }, { format: "webp", quality: 50 }, { width: 120, accept: ["avif", "webp"] }]) {
        begun = 0;
        const [right, ...found] = (await Promise.allSettled([convert(new Uint8Array(data), options), ...[1000, 65536, 333333, 5 << 20].map(size => convert(new ReadableStream({ start(c) { for (let i = 0; i < data.length; i += size) c.enqueue(new Uint8Array(data.subarray(i, i + size))); c.close(); } }), options))]))
            .map(({ value, reason }) => value ? { ...value, data: Buffer.from(value.data).toString("base64") } : reason.code);
        for (const one of found) assert.deepEqual(one, right, name);
        // Of these, one at a time begins with its first bytes. Nobody can tell that from the results.
        assert(begun > 0, name);
        assert.equal(typeof right, ["damaged", "shorter"].includes(name) ? "string" : "object", name);
    }
});
