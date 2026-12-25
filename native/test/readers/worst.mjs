// How long do valid files take that make as much work as possible? Each one is read, or refused by a rule of
// native/proofs/Spec/Limits.lean. The C tests count the work. Times are only for people: node worst.mjs [NAME...]
import { convert } from "../../../dist/lite-node.mjs";
import { check, finish } from "./programs.mjs";
import { groupsOfCodes, sharedData } from "./writers/worst.mjs";

const files = {
    // Each one of 444 groups is in the first lines, and then two of them take turns.
    "webp: two of many groups in turns": [() => groupsOfCodes(1024, 1024, (x, y) => y < 2 ? (256 * y + x) % 444 : y % 25 + 419 * (x & 1))],
    "webp: 250 other groups in each line": [() => groupsOfCodes(1000, 1000, (x, y) => (250 * y + x) % 750), "LIMIT_EXCEEDED"],
    "tiff: strips that share as much as they may": [() => sharedData("lzw", 1, 8192, 160)],
    "tiff: strips that share too much": [() => sharedData("lzw", 1, 8192, 1000), "LIMIT_EXCEEDED"],
    "tiff: tiles that share too much": [() => sharedData("packbits", 1024, 1024, 10000, 16), "LIMIT_EXCEEDED"],
};

const names = process.argv.slice(2);
for (const [name, [make, code = "read"]] of Object.entries(files)) {
    if (names.length && !names.some(some => name.includes(some))) continue;
    const file = make(), start = performance.now();
    const found = await convert(file, { format: "png", width: 16 }).then(() => "read", error => error.code);
    console.log(`${name}: ${file.length} bytes, ${(performance.now() - start).toFixed(0)} ms: ${found}`);
    check(found === code, `${name}: ${found}`, file.subarray(0, 100));
}
finish();
