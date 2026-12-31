import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readdirSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";
import { boundFor, NEVER, parseTable, readTable } from "../native/test/pass-table.mjs";
import { FEW, filesOfModule, loopsWithMark, loopsWithoutMark, markedIn, markingMacros, unmarkedIn } from "../native/test/unmarked.mjs";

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
    assert.deepEqual(without, ["grow.c", "zlib-codes.h", "zlib-says.h"]);
});

// passes.mjs counts only loops with a mark, so nothing else would say that a new file has none.
test("each loop of the common module has a mark, or a reason why it needs none", () => {
    const loops = loopsWithoutMark().map(({ file, line, name, head }) => ({ line, name: `${file} ${name}: ${head}` })), found = new Set(loops.map(({ name }) => name));
    assert.deepEqual(loops.filter(({ name }) => !FEW.has(name)).map(({ line, name }) => `line ${line}: ${name}`), [],
        "Add LOOP(lessens(...)) behind these loops, and their bounds to native/test/passes.txt. If they never have many passes, native/test/unmarked.mjs has a list for them");
    assert.deepEqual([...FEW.keys()].filter(name => !found.has(name)), [], "These reasons are for loops that are gone");
    const files = filesOfModule();
    for (const name of ["look.c", "jpeg-repack.c", "jpeg-levels.h", "vp8/coder.h", "svg/text.c", "complete/codec.c"]) assert(files.includes(name), name);
});

test("only loops with a constant number of passes need no mark", () => {
    const macros = markingMacros(["#define EACH(n) \\\n    LOOP(lessens(n - i))\n#define ROW(n) EACH(n)\n#define OTHER(n) n\n"]);
    const missing = code => unmarkedIn(`static int\nwork(int n)\n{\n${code}\n}\n`, macros).map(({ name, head }) => `${name}: ${head}`);
    for (const code of ["for (int i = 0; i < 16; i++) x++;", "for (int i = 0; i < MOST && n; ++i) x++;", "for (int i = 0; i < sizeof(a) / sizeof(*a); i += 2) x++;", "for (int i = 15; i >= 0; i--) x++;",
        "for (int i = 1; i < 1 << 4; i <<= 1) x++;", "for (int i = 0; i < n; i++) LOOP(lessens(n - i)) x++;", "for (int i = 0; i < n; i++)\n\tROW(n)\n\tx++;", "while (n--) EACH(n) x++;", "do LOOP() {\n} while (n--);",
        "do {\n\tx++;\n} while (0);", "/* for (;;) */ x = \"while (n)\";"]) assert.deepEqual(missing(code), [], code);
    for (const [code, head = code.slice(0, code.lastIndexOf(")") + 1)] of [["for (int i = 0; i < n; i++) x++;"], ["for (;;) x++;"], ["while (n--) x++;"], ["for (; n > 0; n--) x++;"], ["for (int i = n; i >= 0; i--) x++;"],
        ["for (int i = 0; i < 16; i += n) x++;"], ["for (int i = 0; i < 16 || n; i++) x++;"], ["for (int i = 0; i < n; i++) OTHER(n);", "for (int i = 0; i < n; i++)"], ["do {\n\tx++;\n} while (n--);", "do while (n--)"],
        ["do {\n\twhile (n) LOOP() n--;\n} while (x);", "do while (x)"]]) assert.deepEqual(missing(code), [`work: ${head}`], code);
});

// passes.mjs finds this too, but only after a build that counts, and that takes minutes. In 0.12.0, two new copies had no bound until then.
test("each function whose loops or copies count is in the table", () => {
    const bare = name => name.replace(/ \d+$/, ""), table = new Set([...parseTable(readFileSync("native/test/passes.txt", "utf8")).keys(), ...NEVER.keys()].map(bare));
    const missing = loopsWithMark().filter(name => !table.has(name) && !/^zlib-(codes|says)\.h /.test(name));
    assert.deepEqual(missing, [], "Give these a bound in native/test/passes.txt, such as \"copy_area: 1 result + 65536\"");
});

test("a new loop or copy is found, but not one of a constant size", () => {
    const macros = markingMacros(["#define EACH(n) LOOP(lessens(n - i))\n"]), names = code => [...markedIn("a.c", `static int\nwork(int n)\n{\n${code.replace(/^(?!#)/gm, "\t")}\n}\n`, macros)];
    for (const code of ["for (int i = 0; i < n; i++)\n\tLOOP(lessens(n - i))\n\tx++;", "while (n--) EACH(n) x++;", "do LOOP() { x++; } while (n--);"]) assert.deepEqual(names(code), ["a.c work"], code);
    for (const code of ["memcpy(a, b, n);", "memset(a, f(1, 2), 4 * (size_t) n);", "uint8_t *p = try_calloc(n, sizeof(T));"]) assert.deepEqual(names(code), ["a.c work copy"], code);
    for (const code of ["memcpy(a, b, sizeof(*a));", "memset(a, 0, 4 * MOST);", "try_calloc(1, planned_first(sizeof(T)));", "/* memcpy(a, b, n) */", "#ifdef CBMC\nmemcpy(a, b, n);\n#endif", "for (int i = 0; i < 16; i++) x++;"]) assert.deepEqual(names(code), [], code);
    assert.deepEqual(names("#ifdef CBMC\nx++;\n#else\nmemcpy(a, b, n);\n#endif"), ["a.c work copy"]);
});

// The other checks of native/test/prove.sh take many minutes, and this one a moment. A new function with SIMD isn't in its lists.
test("docs/simd.md says for each function with SIMD what shows that it is right", () => {
    execFileSync(process.execPath, [join(import.meta.dirname, "../native/test/vectors.mjs")], { stdio: ["ignore", "ignore", "pipe"], encoding: "utf8" });
});

test("each SIMD instruction has a stand-in for the proofs, and a test", () => {
    execFileSync("bash", [join(import.meta.dirname, "../native/test/simd-names.sh")], { stdio: ["ignore", "ignore", "pipe"], encoding: "utf8" });
});
