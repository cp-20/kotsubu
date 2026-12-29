// Is lzw_says(), which the proofs of the GIF reader have (native/proofs/memory/lzw.h), the same program as
// step() in native/proofs/Spec/LzwPlaces.lean? After each code of random data, both have to know the same.
import { execFileSync } from "node:child_process";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { chanceFor, many } from "./sources.mjs";

const { some, one } = chanceFor(41), build = new URL("../../../build/", import.meta.url).pathname;

// Codes that are in the table, now and then with one that isn't. The width grows as in a reader.
function codes(bits, count) {
    const clear = 1 << bits, out = [];
    let n = clear + 1, w = bits + 1, value = 0, used = 0;
    const wrong = some(3) ? 0 : 400, kind = some(3);
    for (let i = 0; i < count; i++) {
        let code = kind === 0 ? some(n + 1) : kind === 1 ? Math.max(0, n - some(4)) : some(clear);
        if (code === clear + 1 || code === n && n === clear + 1) code = 0;
        if (wrong && !some(wrong)) code = some(1 << w);
        if (!some(kind === 2 ? 5000 : 300)) code = clear;
        value += code * 2 ** used;
        for (used += w; used >= 8; used -= 8, value = Math.floor(value / 256)) out.push(value % 256);
        if (code === clear) [n, w] = [clear + 1, bits + 1];
        else {
            if (n < 4096) n++;
            if (n >> w && w < 12) w++;
        }
    }
    return Buffer.from([...out, value % 256]);
}

// Most are short. A few fill the table.
const files = many(1500, i => {
    const bits = 1 + some(8), full = i % 100 === 0;
    const data = full ? codes(bits, 4500) : some(4) ? codes(bits, some(400)) : Buffer.from(many(some(40), () => some(256)));
    const count = one([1 + some(60), 1 + some(3000), 1e6]), head = Buffer.alloc(13);
    head[0] = bits;
    [count, some(Math.min(count, 5000)), one([some(1 << bits), (1 << bits) + 2 + some(300), some(4096)])].forEach((x, k) => head.writeUInt32LE(x, 1 + 4 * k));
    return Buffer.concat([head, data]);
});
const folder = mkdtempSync(join(tmpdir(), "kotsubu-"));
let steps = 0, wrong = 0;
const ends = {};
try {
    const names = files.map((file, i) => join(folder, String(i)));
    names.forEach((name, i) => writeFileSync(name, files[i]));
    for (let i = 0; i < names.length; i += 100) {
        const some = names.slice(i, i + 100), options = { encoding: "utf8", maxBuffer: 1 << 28 };
        const [ours, defined] = [execFileSync("node", [build + "readers/lzw.cjs", ...some], options), execFileSync(build + "native/lake/bin/show", ["--lzw", ...some], options)].map(t => t.trimEnd().split("\n\n"));
        for (let k = 0; k < some.length; k++) {
            const a = ours[k].split("\n"), b = defined[k].split("\n"), at = a.findIndex((line, j) => line !== b[j]);
            steps += a.length;
            ends[a.at(-1)[0]] = (ends[a.at(-1)[0]] ?? 0) + 1;
            if (at < 0 && a.length === b.length) continue;
            if (wrong++ < 5) console.log(`file ${i + k}, code ${at}: ${a[at]} in C, ${b[at]} in Lean`);
        }
    }
} finally {
    rmSync(folder, { recursive: true });
}
console.log(`${files.length} files with ${steps} codes, ${wrong} are different. ${ends[1]} are complete, ${ends[2]} end too early, ${ends[3]} have a wrong code.`);
if (wrong || !(ends[1] > 100 && ends[2] > 100 && ends[3] > 100)) process.exitCode = 1;
