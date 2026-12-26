import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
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

test("a test that fails doesn't hide the ones behind it", () => {
    const folder = mkdtempSync(join(tmpdir(), "each-")), script = join(folder, "run.sh");
    try {
        writeFileSync(script, "set -e\necho \"$1 starts\"\n[[ $1 != bad* ]]\necho \"$1 is right\"\n");
        const run = (...names) => spawnSync("bash", ["scripts/each.sh", script, ...names], { encoding: "utf8" });
        const some = run("good", "bad", "better", "bad-too"), all = run("good", "better");
        assert.deepEqual([some.status, some.stdout.trim().split("\n")], [1, ["good starts", "good is right", "bad starts", "better starts", "better is right", "bad-too starts",
            "4 tests ran, 2 of them failed: bad bad-too"]]);
        assert.deepEqual([all.status, all.stdout.trim().split("\n").at(-1)], [0, "2 tests ran, 0 of them failed"]);
    } finally {
        rmSync(folder, { recursive: true });
    }
});
