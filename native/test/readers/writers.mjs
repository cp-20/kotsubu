// Compare number in Lean, the observers in memory/writer.h and the C writers.
import { execFileSync } from "node:child_process";
import { closeSync, mkdirSync, openSync, writeFileSync } from "node:fs";
import { resolve } from "node:path";

const root = resolve(import.meta.dirname, "../../.."), proofs = resolve(root, "native/proofs");
const run = (program, args, options) => execFileSync(program, args, { cwd: root, encoding: "utf8", ...options });
run("lake", ["build", "Spec.WriterNumbering", "Spec.WriterFinish"], { cwd: proofs });
const cases = run("lake", ["env", "lean", "--run", "../test/readers/WriterNumbers.lean"], { cwd: proofs, maxBuffer: 1 << 25 })
    .trim().split("\n");
mkdirSync(resolve(root, "build/readers"), { recursive: true });
let symbols = 0, tableCount = 0, streamCount = 0;
for (let family = 1; family <= 4; family++) {
    const binary = `build/readers/writers-${family}.cjs`;
    run("emcc", ["-std=gnu11", "-O2", "-Wall", "-Wextra", "-Werror", "-msimd128", "-mrelaxed-simd", "-Inative",
        `-DFAMILY=${family}`, "native/test/readers/writers.c", "native/output.c", "-sEXIT_RUNTIME=1", "-o", binary]);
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
