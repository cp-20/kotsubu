import assert from "node:assert/strict";
import { readdirSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";
import { boundFor, parseTable, readTable } from "../native/test/pass-table.mjs";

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

test("a constant bound can say that nobody knows whether the loop grows", () => {
    const bounds = parseTable("reader.c\n    row 1: 65536 ?\n    row 2: 65536\n");
    assert.equal(bounds.get("reader.c row 1").open, true);
    assert.deepEqual([...bounds.get("reader.c row 1")], [0, 0, 0, 0, 65536]);
    assert.equal(bounds.get("reader.c row 2").open, undefined);
    assert.throws(() => parseTable("reader.c\n    row: 2 bytes + 65536 ?\n"), /Only a constant bound can be open/);
});

test("a new table only changes the bounds that don't fit any more", () => {
    // Passes, bytes, pixels before and after, frames
    const loop = "deflate.c find", still = [90_000, 5_000, 1_000_000, 1_000_000, 1], movie = [400_000, 5_000, 4_000_000, 4_000_000, 1000];
    const old = [0, 0, 0.125, 1024, 65536];
    assert.equal(boundFor(loop, [still, movie], old), old);
    // Too little room, or none at all
    for (const bound of [undefined, [0, 0, 0.125, 0, 65536], [0, 0, 0, 512, 65536]]) assert.deepEqual(boundFor(loop, [still, movie], bound), [0, 0, 0.5, 0, 65536]);
    // Many small frames have work of their own.
    assert.deepEqual(boundFor(loop, [still, [4_000_000, 5_000, 256_000, 256_000, 1000]]), [0, 0, 0.5, 16384, 65536]);
    // Only the reader knows the file that the picture came from.
    assert.deepEqual(boundFor(loop, [still], [64, 0, 0, 0, 65536]), [0, 0, 0.5, 0, 65536]);
    assert.deepEqual(boundFor("resize.c find", [still], [64, 0, 0, 0, 65536]), [0, 0.5, 0, 0, 65536]);
    assert.deepEqual(boundFor("png-reader.c find", [still], [64, 0, 0, 0, 65536]), [64, 0, 0, 0, 65536]);
});

// passes.mjs finds each single loop, but it needs a module that counts. This one finds a file that got its first promises about loops.
test("each file whose loops count has bounds in the table", () => {
    const table = readFileSync("native/test/passes.txt", "utf8").split("\n"), files = ["", "vp8", "complete"].flatMap(folder => readdirSync(join("native", folder)).filter(name => /\.[ch]$/.test(name)).map(name => join(folder, name).replaceAll("\\", "/")));
    const without = files.filter(name => /^\s*(\}\s*)?(LOOP|COUNTS)\(/m.test(readFileSync(join("native", name), "utf8")) && !table.includes(name));
    // The module that counts takes another way to get memory. The two headers are only for proofs.
    // complete/avif.c belongs to avif-library.wasm, built separately by complete/avif-link.sh.
    assert.deepEqual(without, ["grow.c", "zlib-codes.h", "zlib-says.h", "complete/avif.c"]);
});
