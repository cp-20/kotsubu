import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { test } from "node:test";

function list(...args) {
    return spawnSync("bash", ["native/test/readers/run.sh", "--list", ...args], { encoding: "utf8" });
}

test("format jobs run every reader test once and reject empty or invalid parts", () => {
    function names(...args) {
        const result = list(...args);
        assert.equal(result.status, 0, result.stderr);
        const tests = result.stdout.trim().split("\n");
        assert(tests.every(Boolean));
        return tests;
    }
    const all = names();
    assert.deepEqual([1, 2, 3].flatMap(n => names("--shard", n + "/3")).sort(), all.sort());
    const empty = all.length + 1;
    for (const part of ["0/3", "4/3", "1/0", "1", empty + "/" + empty])
        assert.equal(list("--shard", part).status, 2, part);
    assert.equal(list("--shard").status, 2);
});
