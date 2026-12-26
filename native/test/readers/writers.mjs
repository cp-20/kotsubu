// Compare number in Lean, the observers in memory/writer.h and the C writers.
import { execFileSync, spawnSync } from "node:child_process";
import { closeSync, mkdirSync, openSync, writeFileSync } from "node:fs";
import { resolve } from "node:path";

const root = resolve(import.meta.dirname, "../../.."), proofs = resolve(root, "native/proofs");
const run = (program, args, options) => execFileSync(program, args, { cwd: root, encoding: "utf8", ...options });
run("lake", ["build", "Spec.WriterCallExamples"], { cwd: proofs });
const cases = run("lake", ["env", "lean", "--run", "../test/readers/WriterNumbers.lean"], { cwd: proofs, maxBuffer: 1 << 25 })
    .trim().split("\n");
mkdirSync(resolve(root, "build/readers"), { recursive: true });
let symbols = 0, tableCount = 0, streamCount = 0;
for (let family = 1; family <= 4; family++) {
    const binary = `build/readers/writers-${family}.cjs`;
    run("emcc", ["-std=gnu11", "-O2", "-Wall", "-Wextra", "-Werror", "-msimd128", "-mrelaxed-simd", "-Inative",
        `-DFAMILY=${family}`, "native/test/readers/writers.c", "native/output.c", "-sEXIT_RUNTIME=1", "-o", binary]);
    if (family === 4 || family === 2) {
        const bad = spawnSync(process.execPath, [binary], { cwd: root, encoding: "utf8", input: "-1 0\n" });
        const why = family === 4 ? "put() gets clean bits" : "mask has room";
        if (bad.error || bad.status === 0 || !bad.stderr.includes(why))
            throw new Error("missed " + why + "\n" + bad.stderr.slice(0, 500));
    }
    const tables = cases.filter(s => s.startsWith(family + " ")).map(s => s.slice(2));
    const streams = cases.filter(s => s.startsWith("B" + family + " ")).map(s => s.slice(3));
    if (!tables.length || !streams.length) throw new Error("missing cases for writer " + family);
    // A WebP alphabet can have 1304 entries. Give scanf a regular file
    // so the test is independent of short reads from a pipe.
    const input = resolve(root, `build/readers/writers-${family}.txt`);
    writeFileSync(input, [...tables, "0 0", ...streams, ""].join("\n"));
    const fd = openSync(input, "r");
    try {
        const [n, checked] = run(process.execPath, [binary], { stdio: [fd, "pipe", "inherit"] }).trim().split(" ").map(Number);
        if (n !== tables.reduce((total, s) => total + Number(s.split(" ", 2)[1]), 0)) throw new Error("missed symbols");
        if (checked !== streams.length) throw new Error("missed streams");
        symbols += n;
        tableCount += tables.length;
        streamCount += checked;
    } finally {
        closeSync(fd);
    }
}
if (cases.length !== tableCount + streamCount) throw new Error("unrecognized cases");
console.log(`All ${symbols} codes of ${tableCount} tables and ${streamCount} bit streams agree with Lean.`);

// These are the public C calls, including allocations, prefixes already
// present in the destination, statuses, and final sizes. Give write_block
// the stack used by the compact module, with the stack check enabled.
const calls = "build/readers/writer-calls.cjs";
run("emcc", ["-std=gnu11", "-O2", "-Wall", "-Wextra", "-Werror", "-DWRITER_SAYS", "-msimd128", "-mrelaxed-simd",
    "-Inative", "native/test/readers/writer-calls.c", ...["alpha-mask", "deflate", "deflate-blocks", "deflate-parts", "deflate-paths", "checksums", "output",
        "vp8l", "vp8l-writer", "vp8l-any", "jpeg-writer", "planes"].map(name => `native/${name}.c`),
    "-sSTACK_SIZE=524288", "-sSTACK_OVERFLOW_CHECK=2", "-sEXIT_RUNTIME=1", "-sALLOW_MEMORY_GROWTH=1", "-o", calls]);
const results = run(process.execPath, [calls]);
process.stdout.write(run("lake", ["env", "lean", "--run", "../test/readers/WriterCalls.lean"], { cwd: proofs, input: results }));
