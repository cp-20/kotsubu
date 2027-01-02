// Sources that are read while they come: what src/engine/arriving.mjs promises to those who read them, and how instances are lent for that time
import assert from "node:assert/strict";
import { test } from "node:test";
import { follow } from "../dist/engine/arriving.mjs";
import { readInput } from "../dist/engine/input.mjs";
import { modules } from "../dist/engine/modules.mjs";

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
    // A request that has ended never comes back.
    pool.hold(["core"], () => new Promise(() => {}));
    await new Promise(setImmediate);
    assert.equal(await now(), 4);
});
