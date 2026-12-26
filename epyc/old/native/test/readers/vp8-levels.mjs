// Is vp8_says(), which the proofs of the WebP reader have (native/proofs/memory/vp8.h), the same program as
// step() and blocks() in native/proofs/Spec/Vp8Places.lean? After the levels of a macroblock, both have to know the same.
import { execFileSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { chance, many } from "./sources.mjs";

const { some, one } = chance(43), build = new URL("../../../build/", import.meta.url).pathname;
const CHANCES = 4 * 8 * 3 * 11;

// Some files have large levels, others mostly zeros or ends. A few probabilities are strange.
const files = many(4000, i => {
    const head = Buffer.alloc(15), size = 40 + some(1200), kind = i % 4;
    head[0] = some(2);
    // Number 0 is only there if head[0] says so.
    head[1] = head[0] ? some(25) : 1 + some(24);
    head[2] = head[0] && head[1] > 0 && head[1] < 17 ? 1 + some(15) : some(16);
    head.writeUInt32LE(some(1 << 25), 3);
    head.writeUInt32LE(some(1 << 25), 7);
    head.writeUInt32LE(some(CHANCES), 11);
    const usual = [() => some(256), () => 100 + some(60), j => j % 11 === 0 ? 40 + some(60) : 150 + some(100), j => j % 11 === 0 ? some(40) : some(80)][kind];
    const chances = Buffer.from(many(CHANCES, j => some(12) ? usual(j) : one([0, 1, 128, 254, 255])));
    // The first 8 bits are less than the first range.
    return Buffer.concat([head, chances, Buffer.from(many(size, j => some(j ? 256 : 255)))]);
});
const folder = mkdtempSync(join(tmpdir(), "kotsubu-")), ends = [0, 0, 0], levels = [0, 0, 0];
let wrong = 0, short = 0;

/** Compare both programs. Returns the files with complete macroblocks, without the data behind them. */
function compare(files) {
    const cut = [], names = files.map((file, i) => join(folder, String(i)));
    names.forEach((name, i) => writeFileSync(name, files[i]));
    for (let i = 0; i < names.length; i += 200) {
        const some = names.slice(i, i + 200), options = { encoding: "utf8", maxBuffer: 1 << 26 };
        const [ours, defined] = [execFileSync("node", [build + "readers/vp8-levels.cjs", ...some], options), execFileSync(build + "native/lake/bin/show", ["--vp8", ...some], options)].map(t => t.trimEnd().split("\n"));
        for (let k = 0; k < some.length; k++) {
            const [status, bit, , , , level] = defined[k].split(" ").map(Number), file = files[i + k];
            // Without data, there is no definition.
            if (bit > 8 * (file.length - 15 - CHANCES)) {
                short++;
                continue;
            }
            ends[status]++;
            levels[Math.min(2, Math.abs(level))]++;
            if (status === 1) cut.push(file.subarray(0, 15 + CHANCES + Math.ceil(bit / 8)));
            // The program in Lean stops at a block that breaks a rule, and the reader goes on. If there is no such block,
            // the reader may not say that data is missing.
            if (status === 2 ? ours[k].startsWith("2 ") : ours[k] === `${defined[k]} accepted`) continue;
            if (wrong++ < 5) console.log(`file ${i + k}: ${ours[k]} in C, ${defined[k]} in Lean`);
        }
    }
    return cut;
}

let cut;
try {
    cut = compare(files);
    compare(cut);
} finally {
    rmSync(folder, { recursive: true });
}
console.log(`${files.length} macroblocks, and ${cut.length} of them without any data behind them: ${wrong} are different. ${ends[1]} are complete, ${ends[2]} break a rule, and ${short} have too little data. ${levels.join(", ")} levels are 0, 1 and larger.`);
if (wrong || !(cut.length > 500 && ends[1] === 2 * cut.length && ends[2] > 100 && levels.every(n => n > 100))) process.exitCode = 1;
