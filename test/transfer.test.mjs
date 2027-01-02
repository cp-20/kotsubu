// In Node.js 22, ArrayBuffer.prototype.transfer() ends the whole process if it changes the length of a buffer that came from another thread. Node.js 24 doesn't,
// so these tests look at whether such a buffer stays as it was. The last one needs the oldest Node.js.
import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import test from "node:test";
import { Worker } from "node:worker_threads";
import { convert } from "kotsubu";
import { arrival } from "../dist/engine/arriving.mjs";
import { gone, owned, resized, roomy } from "../dist/engine/input.mjs";
import { receiving } from "../dist/providers/threads/pieces.mjs";

const bytes = n => Uint8Array.from({ length: n }, (_, i) => i * 7 >> 2);

test("only one function changes the length of buffers", () => {
    const files = readdirSync(new URL("../src/", import.meta.url), { recursive: true }).filter(f => /\.m?js$/.test(f));
    assert(files.length > 50);
    const uses = files.flatMap(f => [...readFileSync(new URL("../src/" + f.replaceAll("\\", "/"), import.meta.url), "utf8").replace(/^\s*(\/\/|\/?\*).*$/gm, "").matchAll(/\btransfer(ToFixedLength)?\b/g)].map(() => f.replaceAll("\\", "/")));
    assert.deepEqual(uses, ["engine/input.mjs", "engine/input.mjs"], "Use resized() or gone() of engine/input.mjs");
});

test("a buffer of somebody else stays as it is", () => {
    const right = bytes(1000), other = right.slice(), larger = resized(other, 3000), smaller = resized(other, 10), part = resized(other.subarray(8, 20), 20);
    assert.equal(other.buffer.byteLength, 1000);
    assert.deepEqual([other, larger.subarray(0, 1000), smaller, part.subarray(0, 12)], [right, right, right.subarray(0, 10), right.subarray(8, 20)]);
    assert.deepEqual([larger.length, part.length, roomy(other.subarray(0, 5)).length], [3000, 20, 5]);
    // Ours moves, and so does what resized() has made.
    const again = resized(larger, 5000), ours = owned(right.slice());
    assert.deepEqual([larger.buffer.byteLength, again.length, roomy(again.subarray(0, 5)).length], [0, 5000, 5000]);
    assert.deepEqual(resized(ours, 2000).subarray(0, 1000), right);
    assert.equal(ours.buffer.byteLength, 0);
    gone(again);
    assert.equal(again.buffer.byteLength, 0);
});

test("a source whose first bytes are from another thread gets a buffer of its own", async () => {
    for (const before of [false, true]) for (const offset of [0, 16]) {
        const all = bytes(300_000), from = receiving(() => {}), head = all.slice(0, 100_000), moved = new Uint8Array(head.length + offset);
        moved.set(head, offset);
        const source = arrival({}).open(from, false, moved.subarray(offset), { size: all.length, turn() {} });
        for (let at = head.length; at < all.length; at += 50_000) from.put(all.slice(at, at + 50_000));
        from.put(new Uint8Array(0));
        if (before) await source.next();
        assert.deepEqual(await source.all(before ? head.slice() : undefined), all);
        assert.equal(moved.buffer.byteLength, head.length + offset);
        assert.deepEqual(source.take(), all);
    }
});

test("convert() takes a stream of pieces from a thread of the caller", async () => {
    const file = Buffer.alloc(1_500_054), W = 500;
    // A BMP file, which is never read while it comes
    file.write("BM"); file.writeUInt32LE(file.length, 2); file.writeUInt32LE(54, 10); file.writeUInt32LE(40, 14); file.writeInt32LE(W, 18); file.writeInt32LE(1000, 22); file.writeUInt16LE(1, 26); file.writeUInt16LE(24, 28);
    for (let i = 54; i < file.length; i++) file[i] = (i - 54) / 3 / W;
    const right = await convert(file, { width: 50 }), worker = new Worker(`
        const { parentPort, workerData } = require("node:worker_threads");
        for (let at = 0; at <= workerData.length; at += 200_000) { const piece = workerData.slice(at, at + 200_000); parentPort.postMessage(piece, [piece.buffer]); }
        parentPort.postMessage(null);`, { eval: true, workerData: new Uint8Array(file) });
    const stream = new ReadableStream({ start(c) { worker.on("message", piece => piece ? c.enqueue(piece) : c.close()); worker.on("error", e => c.error(e)); } });
    assert.deepEqual((await convert(stream, { width: 50 })).data, right.data);
    await worker.terminate();
});
