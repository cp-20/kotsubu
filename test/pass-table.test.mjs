import assert from "node:assert/strict";
import { test } from "node:test";
import { readTable } from "../native/test/pass-table.mjs";

test("a new loop in a partly exempt function still needs its own bound", () => {
    const table = "reader.c\n    row 2: 0.5 bytes + 3 frames + 65536\n";
    const never = new Map([["reader.c row 1", "Only reached on a retry."]]);
    const loops = new Set(["reader.c row 1", "reader.c row 2"]);
    assert.deepEqual(readTable(table, loops, never).get("reader.c row 2"), [0.5, 0, 0, 3, 65536]);
    loops.add("reader.c row 3");
    loops.add("reader.c row 4");
    // All of them at once, and also those that are gone
    assert.throws(() => readTable(table + "    old: 1\n", loops, never), /No bound for reader.c row 3, reader.c row 4. Obsolete bound for reader.c old$/);
    loops.delete("reader.c row 3");
    loops.delete("reader.c row 4");
    assert.throws(() => readTable(table + "    old: 1\n", loops, never), /Obsolete bound for reader.c old/);
    assert.throws(() => readTable(table + table, loops, never), /repeated bound/);
    assert.throws(() => readTable(table.replace("0.5", "unknown"), loops, never), /Invalid bound/);
    assert.throws(() => readTable(table, loops, new Map([["reader.c row 1", " "]])), /Unexplained exception/);
    loops.delete("reader.c row 1");
    assert.throws(() => readTable(table, loops, never), /Obsolete exception/);
});
