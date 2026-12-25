// How long do valid files take that make as much work as possible? Each one is read, or refused by a rule of
// native/proofs/Spec/Limits.lean or docs/api.md. The C tests count the work. Times are only for people:
// node worst.mjs [--largest] [NAME...]
import sharp from "sharp";
import { convert, metadata } from "../../../dist/lite-node.mjs";
import { check, finish } from "./programs.mjs";
import { chance } from "./sources.mjs";
import { blocksForBytes, clearedPixels, framesWithGroups, framesWithLargeCodes, groupsOfCodes, manyScans, restarts, sharedData, sharedTables, shortRuns, smallFrames, tilesWithGroups } from "./writers/worst.mjs";

const largest = process.argv[2] === "--largest", names = process.argv.slice(largest ? 3 : 2);
const size = (usual, large) => largest ? large : usual;
const noise = (side, channels = 3) => sharp(chance(1).noise(side * side * channels), { raw: { width: side, height: side, channels } });
const limit = "LIMIT_EXCEEDED", whole = {}, small = { width: 16 };

// What makes the file, what our package says about it, and options that need all of it
const files = {
    // Each one of 444 groups is in the first lines, and then two of them take turns.
    "webp: two of many groups in turns": [() => groupsOfCodes(1024, 1024, (x, y) => y < 2 ? (256 * y + x) % 444 : y % 25 + 419 * (x & 1))],
    "webp: 250 other groups in each line": [() => groupsOfCodes(1000, 1000, (x, y) => (250 * y + x) % 750), limit],
    "webp: frames with other groups in each line": [() => framesWithGroups(3), limit],
    "webp: frames with large codes": [() => framesWithLargeCodes(...size([100, 5], [1000, 280]))],
    "webp: frames with large codes of several lengths": [() => framesWithLargeCodes(...size([100, 2], [1000, 33]), true)],
    "webp: lossy noise": [() => noise(size(512, 1750)).webp({ quality: 100, effort: 0 }).toBuffer()],
    "png: a block for each byte": [() => blocksForBytes(size(100, 700))],
    "png: noise": [() => noise(size(512, 1600)).png({ compressionLevel: 1 }).toBuffer()],
    "png: interlaced noise with 16 bits": [() => noise(size(512, 1100)).toColourspace("rgb16").png({ compressionLevel: 1, progressive: true }).toBuffer()],
    "gif: a new table for each pixel": [() => clearedPixels(size(1000, 3300))],
    "gif: frames with a single pixel": [() => smallFrames(size(100, 1000))],
    "bmp: runs of a single pixel": [() => shortRuns(size(500, 2000))],
    "tiff: strips that share as much as they may": [() => largest ? sharedData("lzw", 1, 4, 8200000) : sharedData("lzw", 1, 8192, 160)],
    "tiff: strips that share too much": [() => sharedData("lzw", 1, 8192, 1000), limit],
    "tiff: tiles that share too much": [() => sharedData("packbits", 1024, 1024, 10000, 16), limit],
    "tiff: tiles that are WebP files with many groups": [() => tilesWithGroups(3), limit],
    "tiff: tiles that share tables": [() => sharedTables(1000, 3500)],
    "tiff: tiles that share large tables": [() => sharedTables(1000, 200000), limit],
    "tiff: small tiles with JPEG data": [() => noise(size(512, 2048), 1).tiff({ compression: "jpeg", quality: 50, tile: true, tileWidth: 16, tileHeight: 16 }).toBuffer()],
    "jpeg: a scan for each bit": [() => manyScans(...size([1448, 1448], [8000, 6500]), 63 * 14 + 1), "read", size(whole, { width: 2000 })],
    "jpeg: scans without end": [() => manyScans(1448, 1448, 20000), "DECODE_FAILED", whole],
    "jpeg: a restart marker for each block": [() => restarts(size(2048, 7168))],
    "jpeg: noise in many scans": [() => noise(size(512, 1600)).jpeg({ quality: 100, progressive: true, chromaSubsampling: "4:4:4" }).toBuffer(), "read", whole],
};

for (const [name, [make, code = "read", options = small]] of Object.entries(files)) {
    if (names.length && !names.some(some => name.includes(some))) continue;
    const file = await make(), { width, height, frames = 1 } = await metadata(file).catch(() => ({}));
    const once = async () => {
        const start = process.cpuUsage();
        const found = await convert(file, { format: "png", ...options }).then(() => "read", error => error.code);
        return [found, process.cpuUsage(start).user / 1000];
    };
    await once();
    const [found, time] = await once(), each = n => (time * 1e6 / n).toFixed(1);
    console.log(`${name}: ${found}, ${time.toFixed(0)} ms for ${file.length} bytes${width ? ` and ${width} × ${height} × ${frames} pixels, ${each(file.length)} ns for each byte or ${each(width * height * frames)} for each pixel` : ""}`);
    check(found === code, `${name}: ${found}`, file.subarray(0, 100));
}
finish();
