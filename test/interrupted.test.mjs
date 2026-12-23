import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import { promisify } from "node:util";
import { modules } from "../dist/engine/modules.mjs";

// Node.js aborts if a promise is interrupted while there are async hooks. In
// many versions the test runner has some, so these cases run without it.
const script = fileURLToPath(new URL("interrupted.mjs", import.meta.url));
for (const [name, title] of [
    ["convert", "the next request gets another instance after one was interrupted"],
    ["load", "nobody waits for an instance after its request was interrupted"],
    ["stream", "a stream can be interrupted while it is decoded"],
]) test(title, async () => {
    const { stdout } = await promisify(execFile)(process.execPath, [script, name], { timeout: 30000 });
    assert.equal(stdout, "passed\n");
});

test("an abandoned stream does not reserve the codec forever", async t => {
    let now = 1000;
    t.mock.method(Date, "now", () => now);
    const pool = modules({ core: async () => ({ HEAPU8: new Uint8Array(8), _exhausted: () => 0 }) });
    const first = await pool.take();
    assert(first.core);
    assert.equal(await pool.take(), undefined);
    now += 60000;
    const second = await pool.take();
    assert(second.core);
    // The first one is no longer in use, whatever it does.
    assert.equal(pool.resume(first, () => "result"), undefined);
    pool.release(first);
    assert.equal(await pool.take(), undefined);
    assert.equal(pool.resume(second, () => "result"), "result");
    pool.release(second);
    assert.equal((await pool.take()).core, second.core);
});
