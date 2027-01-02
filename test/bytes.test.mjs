import assert from "node:assert/strict";
import { test } from "node:test";
import { runInNewContext } from "node:vm";
import { convert, optimize, metadata, KotsubuError, MAX_INPUT_BYTES } from "kotsubu";
import { chunk, movie, png, stream as pieces } from "./inputs.mjs";

function stream(...parts) {
    return new ReadableStream({
        start(c) {
            for (const part of parts) c.enqueue(part);
            c.close();
        },
    });
}

const invalid = e => e instanceof KotsubuError && e.code === "INVALID_INPUT";

test("views, including a Buffer on a resized ArrayBuffer, have their own offset and length", async () => {
    const file = movie(), n = file.length;
    const buffer = new ArrayBuffer(n + 4, { maxByteLength: n + 64 });
    const tracking = new Uint8Array(buffer, 4);
    tracking.set(file);
    const fixed = Buffer.from(buffer, 4, n);
    buffer.resize(n + 16);
    const whole = new ArrayBuffer(0, { maxByteLength: n });
    whole.resize(n);
    new Uint8Array(whole).set(file);
    for (const call of [convert, optimize, metadata]) {
        const expected = await call(file);
        for (const input of [fixed, tracking.subarray(0, n), whole, stream(fixed.subarray(0, 1), fixed.subarray(1))])
            assert.deepEqual(await call(input), expected);
    }
    buffer.resize(n + 4);
    const result = await optimize(tracking);
    assert.equal(result.action, "original");
    buffer.resize(0);
    assert.deepEqual(result.data, file);
    assert.equal(result.data.buffer.byteLength, n);
});

test("bytes made in another JavaScript realm are still bytes", async () => {
    const file = png(), expected = await metadata(file);
    const view = runInNewContext("new Uint8Array(file)", { file });
    for (const input of [view, view.buffer, stream(view)])
        assert.deepEqual(await metadata(input), expected);
});

test("a detached ArrayBuffer and its views are invalid inputs", async () => {
    const view = new Uint8Array(1);
    view.buffer.transfer();
    for (const input of [view.buffer, view, new SharedArrayBuffer(10), new Uint8Array(new SharedArrayBuffer(10))])
        await assert.rejects(convert(input), invalid);
});

test("other inputs cannot stand in for bytes or a readable stream", async () => {
    for (const input of [null, undefined, new Uint16Array(8), new DataView(new ArrayBuffer(8)),
        Buffer.from(movie()).toString("base64"), { getReader() { return {}; } }])
        await assert.rejects(metadata(input), invalid);
});

test("streams of another implementation work like our own", async () => {
    const chunks = [movie().subarray(0, 40), movie().subarray(40)];
    let released = false;
    const body = { locked: false, getReader: () => ({
        read: async () => ({ done: !chunks.length, value: chunks.shift() }),
        cancel: async () => {}, releaseLock() { released = true; },
    }) };
    assert.deepEqual(await metadata(body), await metadata(movie()));
    assert(released);
});

test("an unusable chunk after an image still cancels the stream and releases the reader", async () => {
    const detached = new Uint8Array(1), outside = new Uint8Array(new ArrayBuffer(8, { maxByteLength: 8 }), 4);
    detached.buffer.transfer();
    outside.buffer.resize(0);
    for (const chunk of [new Uint8Array(new SharedArrayBuffer(1)), detached, outside, new ArrayBuffer(5),
        new Uint8ClampedArray(3), new DataView(new ArrayBuffer(4)), null]) {
        let reason;
        const body = new ReadableStream({
            start(c) { c.enqueue(movie()); c.enqueue(chunk); },
            pull(c) { c.close(); },
            cancel(error) { reason = error; throw new Error("transport already closed"); },
        }, { highWaterMark: 0 });
        await assert.rejects(optimize(body), error => invalid(error) && error === reason);
        assert(!body.locked);
    }
});

test("empty chunks count for nothing, even at the limit", async () => {
    const file = png(5, 7), padding = chunk("reSt", Buffer.alloc(MAX_INPUT_BYTES - file.length - 12));
    const start = file.subarray(0, 33), end = file.subarray(33), empty = new Uint8Array();
    const body = stream(empty, start, empty, padding, empty, end, empty);
    const info = await metadata(body);
    assert.deepEqual(info, { ...await metadata(file), byteLength: MAX_INPUT_BYTES });
    assert(!body.locked);
    await assert.rejects(metadata(stream(start, padding, end, Uint8Array.of(0))), { code: "LIMIT_EXCEEDED" });
    await assert.rejects(metadata(stream(empty, empty)), invalid);
});

test("a locked stream stays with its reader and cancellation need not finish", async () => {
    const body = stream(movie()), reader = body.getReader();
    await assert.rejects(metadata(body), invalid);
    assert(body.locked);
    reader.releaseLock();
    assert.deepEqual(await metadata(body), await metadata(movie()));

    const [first, second] = stream(null).tee();
    await assert.rejects(convert(first), invalid);
    assert(!first.locked);
    await second.cancel();
});

test("a stream is consumed once, including one supplied by a Blob", async () => {
    const file = movie();
    for (const call of [convert, optimize, metadata]) {
        const expected = await call(file);
        assert.deepEqual(await call(new Blob([file])), expected);
        for (const body of [new Blob([file]).stream(), pieces(file, 1)]) {
            assert.deepEqual(await call(body), expected);
            assert(!body.locked);
            await assert.rejects(call(body), invalid);
            assert(!body.locked);
        }
    }
});

test("the caller can cancel before reading or abort a pipe during a read", async () => {
    const cancelled = stream(movie());
    await cancelled.cancel();
    await assert.rejects(metadata(cancelled), invalid);
    assert(!cancelled.locked);

    for (const call of [convert, optimize, metadata]) {
        const abort = new AbortController(), reason = new Error("cancelled");
        const source = new ReadableStream({
            start(c) { c.enqueue(movie()); },
            pull() { abort.abort(reason); },
        }, { highWaterMark: 0 });
        const body = source.pipeThrough(new TransformStream(), { signal: abort.signal });
        await assert.rejects(call(body), error => error === reason);
        assert(!body.locked);
    }
});
