// How long do valid files take that make as much work as possible? Each one is read, or refused by a rule of
// native/proofs/Spec/Limits.lean. The C tests count the work. Times are only for people: node worst.mjs [NAME...]
import { convert } from "../../../dist/lite-node.mjs";
import { check, finish } from "./programs.mjs";
import { groupsOfCodes, manyScans, sharedData, sharedTables } from "./writers/worst.mjs";

const files = {
    // Each one of 444 groups is in the first lines, and then two of them take turns.
    "webp: two of many groups in turns": [() => groupsOfCodes(1024, 1024, (x, y) => y < 2 ? (256 * y + x) % 444 : y % 25 + 419 * (x & 1))],
    "webp: 250 other groups in each line": [() => groupsOfCodes(1000, 1000, (x, y) => (250 * y + x) % 750), "LIMIT_EXCEEDED"],
    "tiff: strips that share as much as they may": [() => sharedData("lzw", 1, 8192, 160)],
    "tiff: strips that share too much": [() => sharedData("lzw", 1, 8192, 1000), "LIMIT_EXCEEDED"],
    "tiff: tiles that share too much": [() => sharedData("packbits", 1024, 1024, 10000, 16), "LIMIT_EXCEEDED"],
    "tiff: tiles that share tables": [() => sharedTables(1000, 3500)],
    "tiff: tiles that share large tables": [() => sharedTables(1000, 200000), "LIMIT_EXCEEDED"],
    "jpeg: a scan for each bit": [() => manyScans(1448, 1448, 63 * 14 + 1), "read", 1448],
    "jpeg: scans without end": [() => manyScans(1448, 1448, 20000), "DECODE_FAILED", 1448],
};

const names = process.argv.slice(2);
for (const [name, [make, code = "read", width = 16]] of Object.entries(files)) {
    if (names.length && !names.some(some => name.includes(some))) continue;
    const file = make(), start = process.cpuUsage();
    const found = await convert(file, { format: "png", width }).then(() => "read", error => error.code), time = process.cpuUsage(start).user / 1000;
    console.log(`${name}: ${file.length} bytes, ${time.toFixed(0)} ms, ${(time * 1e6 / file.length).toFixed(1)} ns for each byte: ${found}`);
    check(found === code, `${name}: ${found}`, file.subarray(0, 100));
}
finish();
