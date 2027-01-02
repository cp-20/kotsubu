// Sources that are read while they come: what src/engine/arriving.mjs promises to those who read them, and how instances are lent for that time
import assert from "node:assert/strict";
import { test } from "node:test";
import { follow } from "../dist/engine/arriving.mjs";
import { readInput } from "../dist/engine/input.mjs";
import { modules } from "../dist/engine/modules.mjs";
import { convert } from "kotsubu";
import sharp from "sharp";

const file = Uint8Array.from({ length: 3 << 20 }, (_, i) => i * 7 % 251), opens = () => true;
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
    const data = await readInput(stream(1 << 16)[0], { opens: () => { asked++; return false; } });
    assert.deepEqual([Buffer.from(data).equals(file), asked], [true, 1]);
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
    const pool = modules({ core: () => ({ id: ++made, HEAPU8: new Uint8Array(8), _exhausted: () => 0 }) }), ends = [], hold = size => pool.hold(["core"], ({ core }, moves) => new Promise(f => ends.push([f, moves, core.id])), size), now = () => new Promise(setImmediate), large = 9 << 20;
    const first = hold(0);
    await now();
    assert.equal(await hold(1 << 20), undefined, "a small one next to another one");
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

test("a large JPEG file is the same picture, whatever the pieces are, and also if it has to wait for all of its bytes", async () => {
    const w = 1400, h = 1000, noise = Buffer.alloc(3 * w * h).map((_, i) => 128 + 90 * Math.sin(i / 997) + i * 7919 % 61), raw = sharp(noise, { raw: { width: w, height: h, channels: 3 } });
    const [usual, progressive] = await Promise.all([{}, { progressive: true }].map(more => raw.clone().jpeg({ quality: 96, ...more }).toBuffer())), damaged = Buffer.from(usual);
    assert(usual.length > 1 << 20 && progressive.length > 1 << 20);
    damaged.fill(0xff, 700000, 700100);
    // Something else behind the picture, as some phones have it, and a file that ends too early
    const files = { usual, progressive, damaged, longer: Buffer.concat([usual, noise.subarray(0, 300000)]), shorter: usual.subarray(0, 1200000) };
    for (const [name, data] of Object.entries(files)) for (const options of [{ width: 300, format: "webp" }, { width: 200, height: 300, fit: "cover", format: "jpeg" }, { format: "webp", quality: 50 }, { width: 120, accept: ["avif", "webp"] }]) {
        const [right, ...found] = (await Promise.allSettled([convert(new Uint8Array(data), options), ...[1000, 65536, 333333, 5 << 20].map(size => convert(new ReadableStream({ start(c) { for (let i = 0; i < data.length; i += size) c.enqueue(new Uint8Array(data.subarray(i, i + size))); c.close(); } }), options))]))
            .map(({ value, reason }) => value ? { ...value, data: Buffer.from(value.data).toString("base64") } : reason.code);
        for (const one of found) assert.deepEqual(one, right, name);
        assert.equal(typeof right, ["damaged", "shorter"].includes(name) ? "string" : "object", name);
    }
});
