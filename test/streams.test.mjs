// How a Worker reads streams. Only workerd fills buffers of ours, so Node.js can't show this.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { cpSync, mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, test } from "node:test";
import { fileURLToPath } from "node:url";
import { MAX_INPUT_BYTES, optimize } from "kotsubu";
import { bundle, worker } from "../scripts/workerd.mjs";
import { movie, png } from "./inputs.mjs";

// The bundler only wants to write next to the Worker.
const folder = mkdtempSync(join(tmpdir(), "kotsubu-streams-"));
cpSync(fileURLToPath(new URL("../dist", import.meta.url)), join(folder, "dist"), { recursive: true });
cpSync(fileURLToPath(new URL("stream-worker.mjs", import.meta.url)), join(folder, "index.mjs"));
const app = worker(bundle(folder));
after(async () => {
    await app.dispose();
    rmSync(folder, { recursive: true, force: true });
});

const start = 512 << 10, step = 2 << 20, body = n => Buffer.alloc(n, Uint8Array.from({ length: 251 }, (_, i) => i * 7));
const digest = bytes => createHash("sha256").update(bytes).digest("hex");
const pause = ms => new Promise(f => setTimeout(f, ms));

async function ask(path, body, more) {
    const response = await app.dispatchFetch("http://localhost/" + path, { method: "POST", body, duplex: "half", ...more });
    assert.equal(response.status, 200, path);
    return response;
}
const read = async (source, body) => (await ask("read/" + source, body)).json();

// These hold bytes, and "made" ones follow the rules of streams in different ways.
const direct = ["request", "blob", "response", "tee", "made", "made-start", "made-later", "made-fills", "made-chunks"];
const others = ["transform", "ordinary", "foreign"];

test("every kind of stream gives all of its bytes, at each size around those of our buffer", async () => {
    for (const source of [...direct, ...others])
        for (const n of [1, 4095, 4097, start - 1, start, start + 1, 4 * start, 4 * start + 1, step + 77]) {
            const file = body(n), { reads, ...out } = await read(source, file);
            assert.deepEqual(out, { bytes: n, digest: digest(file), locked: false }, `${source}, ${n} bytes`);
            // The number of pieces is what makes a stream slow.
            if (direct.includes(source)) assert(reads >= 1 && reads <= 8, `${source}, ${n} bytes: ${reads} reads`);
            else assert.equal(reads, 0, source);
        }
});

test("streams that arrive together or one after another keep their own bytes", async () => {
    const files = [20000, 3 * start, 90000, 300000, start, 1].map((n, i) => body(n).map(x => x + 40 * i));
    const expected = files.map(file => ({ bytes: file.length, digest: digest(file) }));
    for (const order of ["together", "after"])
        for (let round = 0; round < 3; round++)
            assert.deepEqual(await (await ask(order, Buffer.concat(files), { headers: { sizes: files.map(file => file.length).join() } })).json(), expected, order);
});

test("exactly 32 MiB are fine, and one byte more is refused before the rest arrives", async () => {
    const file = body(MAX_INPUT_BYTES);
    for (const source of ["request", "made", "ordinary"]) {
        const { bytes, digest: found } = await read(source, file);
        assert.deepEqual([bytes, found], [MAX_INPUT_BYTES, digest(file)], source);
    }
    for (const source of ["request", "ordinary"])
        assert.deepEqual(await read(source, body(MAX_INPUT_BYTES + 1)), { error: "LIMIT_EXCEEDED", locked: false }, source);
    const { given, cancelled, ...out } = await read("endless", body(1));
    assert.deepEqual(out, { error: "LIMIT_EXCEEDED", locked: false });
    assert(cancelled && given <= MAX_INPUT_BYTES + step, `${given} bytes were read.`);
});

test("streams that can't be read give the same errors as in Node.js", async () => {
    const file = body(9000);
    assert.deepEqual(await read("locked", file), { error: "INVALID_INPUT", locked: true });
    for (const source of ["empty", "cancelled", "used", "words", "nothing"])
        assert.deepEqual(await read(source, file), { error: "INVALID_INPUT", locked: false }, source);
    for (const source of ["fails", "made-fails"])
        assert.deepEqual(await read(source, file), { error: "transport", locked: false }, source);
});

test("a slow request gives the same result as the whole file", async () => {
    const noisy = png(384, 320, true), small = movie();
    for (const [file, options] of [[noisy, { width: 96, height: 96 }], [noisy, { format: "png", width: 50 }], [small, { width: 96, height: 96 }]])
        for (const [size, ms] of [[4096, 1], [40000, 8]]) {
            const slow = new ReadableStream({
                async start(c) {
                    for (let i = 0; i < file.length; i += size) {
                        c.enqueue(new Uint8Array(file.subarray(i, i + size)));
                        await pause(ms);
                    }
                    c.close();
                },
            });
            const response = await ask("optimize", slow, { headers: { options: JSON.stringify(options) } });
            const expected = await optimize(file, options);
            assert.deepEqual(new Uint8Array(await response.arrayBuffer()), new Uint8Array(expected.data));
            assert.equal(response.headers.get("action"), expected.action);
        }
});
