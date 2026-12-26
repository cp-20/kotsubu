import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import { promisify } from "node:util";

// Node.js aborts if a promise is interrupted while there are async hooks. In
// many versions the test runner has some, so these cases run without it.
const script = fileURLToPath(new URL("interrupted.mjs", import.meta.url));
for (const [name, title] of [
    ["convert", "the next request gets another instance after one was interrupted"],
    ["load", "nobody waits for an instance after its request was interrupted"],
    ["stream", "a stream can be interrupted while its picture is converted"],
]) test(title, async () => {
    const { stdout } = await promisify(execFile)(process.execPath, [script, name], { timeout: 30000 });
    assert.equal(stdout, "passed\n");
});
