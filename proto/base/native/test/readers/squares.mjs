// Is says_step(), which the proofs of the JPEG reader have (native/proofs/memory/jpeg-squares.h), the same program as
// step() in native/proofs/Spec/JpegPlaces.lean? After each code of random squares, both have to know the same.
import { execFileSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { chance, many } from "./sources.mjs";

const { some, one, often } = chance(43), build = new URL("../../../build/", import.meta.url).pathname;

// A code for these symbols. Its lengths are those of a binary tree, whose leaves were split at random places, without
// the last leaf, whose codeword has only ones. The first symbols are the most likely ones.
function code(symbols) {
    const even = often(50), leaves = [0];
    while (leaves.length <= symbols.length) {
        const open = leaves.map((n, i) => i).filter(i => leaves[i] < 16), least = Math.min(...leaves);
        const i = even ? leaves.indexOf(least) : one(open), n = leaves[i] + 1;
        leaves.splice(i, 1, n, n);
    }
    const sorted = leaves.sort((a, b) => a - b).slice(0, symbols.length), counts = many(16, i => sorted.filter(n => n === i + 1).length);
    let next = 0;
    const words = new Map();
    sorted.forEach((n, i) => {
        if (i) next = (next + 1) * 2 ** (n - sorted[i - 1]);
        words.set(symbols[i], next.toString(2).padStart(n, "0"));
    });
    return { bytes: [...counts, ...symbols], words };
}

function mixed(list) {
    for (let i = list.length - 1; i > 0; i--) {
        const k = some(i + 1);
        [list[i], list[k]] = [list[k], list[i]];
    }
    return list;
}

// Most squares are valid, and some have runs that lead behind their end, or codes and sizes that don't exist.
const files = many(3000, () => {
    const valid = often(85), sizes = mixed(many(valid ? 12 : 16, i => i)).slice(0, 1 + some(12)), most = one([1, 3, 10]);
    const pairs = mixed(many(150, i => (i / 10 | 0) << 4 | i % 10 + 1).concat(many(10, i => 0xf1 + i))).filter(s => (s & 15) <= most);
    const rare = valid ? [] : many(1 + some(3), () => some(256)), others = [...new Set([...pairs.slice(0, 1 + some(one([4, 30, 150]))), 0, 0xf0, ...rare])];
    const first = code(sizes), rest = code(often(50) ? mixed(others) : others), length = one([2, 6, 64]);
    const random = n => many(n, () => some(2)).join("");
    let bits = first.words.get(sizes[0]) + random(sizes[0]), k = 1;
    for (let i = 0; i < length && k < 64; i++) {
        const symbol = often(valid ? 100 : 95) ? one(others) : 0, next = k + (symbol >> 4) + 1;
        if (valid && (next > 64 || symbol === 0 || symbol === 0xf0 && next === 64)) continue;
        bits += rest.words.get(symbol) + random(symbol & 15);
        k = next;
    }
    if (k < 64) bits += rest.words.get(0);
    bits += random(40);
    const data = many(Math.ceil(bits.length / 8), i => parseInt(bits.slice(8 * i, 8 * i + 8).padEnd(8, "0"), 2));
    return Buffer.from([...first.bytes, ...rest.bytes, some(256), some(63), ...data]);
});
const folder = mkdtempSync(join(tmpdir(), "kotsubu-"));
let steps = 0, wrong = 0;
const ends = { 1: 0, w: 0 };
try {
    const names = files.map((file, i) => join(folder, String(i)));
    names.forEach((name, i) => writeFileSync(name, files[i]));
    for (let i = 0; i < names.length; i += 500) {
        const some = names.slice(i, i + 500), options = { encoding: "utf8", maxBuffer: 1 << 28 };
        const [ours, defined] = [execFileSync("node", [build + "readers/squares.cjs", ...some], options), execFileSync(build + "native/lake/bin/show", ["--squares", ...some], options)]
            .map(t => t.trimEnd().split("\n\n"));
        for (let k = 0; k < some.length; k++) {
            const a = ours[k].split("\n"), b = defined[k].split("\n"), at = a.findIndex((line, j) => line !== b[j]);
            steps += a.length;
            ends[a.at(-1)[0]]++;
            if (at < 0 && a.length === b.length) continue;
            if (wrong++ < 5) console.log(`file ${i + k}, code ${at}: ${a[at]} in C, ${b[at]} in Lean`);
        }
    }
} finally {
    rmSync(folder, { recursive: true });
}
console.log(`${files.length} squares with ${steps} codes, ${wrong} are different. ${ends[1]} are complete, ${ends.w} break a rule.`);
if (wrong || !(ends[1] > 2000 && ends.w > 100)) process.exitCode = 1;
