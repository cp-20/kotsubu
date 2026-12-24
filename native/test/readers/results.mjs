// Do the results of the built package keep all rules of their formats, as native/proofs/Spec/Strict.lean
// has them? Readers are often less strict: node results.mjs [COUNT [SEED]]
import { execFileSync } from "node:child_process";
import { mkdirSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { crc32, deflateSync } from "node:zlib";
import { convert } from "../../../dist/lite-node.mjs";
import { apngOf } from "../../../test/inputs.mjs";

const [count = 1500, first = 1] = process.argv.slice(2).map(Number);
const build = new URL("../../../build/", import.meta.url).pathname, show = build + "native/lake/bin/show", folder = build + "readers/results";

let seed = first;
const some = n => Math.floor((seed = Math.imul(1664525, seed) + 1013904223 >>> 0) * n / 2 ** 32);
const one = list => list[some(list.length)];

// Rows of a PNG file with four samples for a pixel. The pictures have noise, few colors, slopes or a single
// color, and all of them can have any alpha.
function rows(w, h) {
    const kind = some(4), alpha = some(4), colors = Array.from({ length: 1 + some(80) }, () => [some(256), some(256), some(256)]);
    const all = Buffer.alloc((1 + 4 * w) * h), steps = [some(9) - 4, some(9) - 4, some(5) - 2];
    let color = colors[0];
    for (let y = 0; y < h; y++)
        for (let x = 0; x < w; x++) {
            if (kind === 0) color = [some(256), some(256), some(256)];
            if (kind === 1 && !some(5)) color = one(colors);
            if (kind === 2) color = steps.map((step, i) => colors[0][i] + step * x + steps[(i + 1) % 3] * y + some(2) & 255);
            all.set([...color, [255, 255, x + y & 4 ? 255 : 0, some(256)][alpha]], (1 + 4 * w) * y + 1 + 4 * x);
        }
    return all;
}

// A profile for RGB without any tags
function profile() {
    const data = Buffer.alloc(132 + 4 * some(30));
    data.writeUInt32BE(data.length);
    data.write("RGB ", 16);
    data.write("acsp", 36);
    return data;
}
function chunk(name, data) {
    const all = Buffer.concat([Buffer.alloc(4), Buffer.from(name), data, Buffer.alloc(4)]);
    all.writeUInt32BE(data.length);
    all.writeUInt32BE(crc32(all.subarray(4, -4)), all.length - 4);
    return all;
}

// A PNG file with so many frames
function source(count) {
    const w = 1 + some(48), h = 1 + some(48), frames = [];
    for (let k = count; k; k--) {
        const x = frames.length ? some(w) : 0, y = frames.length ? some(h) : 0;
        const size = frames.length ? { w: 1 + some(w - x), h: 1 + some(h - y) } : { w, h };
        frames.push({ x, y, ...size, rows: some(9) ? rows(size.w, size.h) : Buffer.alloc((1 + 4 * size.w) * size.h),
            delay: some(300), unit: one([10, 100, 1000]), gone: some(3), blend: some(2) });
    }
    const chunks = some(3) ? [] : [chunk("iCCP", Buffer.concat([Buffer.from("a\0\0"), deflateSync(profile())]))];
    return apngOf(w, h, { frames, plays: some(4), chunks });
}

const names = [], jobs = [];
rmSync(folder, { recursive: true, force: true });
mkdirSync(folder, { recursive: true });
while (jobs.length < count) {
    const moving = !some(3);
    const options = { format: one(["webp", "webp", "png", ...moving ? [] : ["jpeg", "baseline-jpeg"]]), quality: one([1 + some(100), 80, 90, 100]) };
    if (!some(3)) options.width = 1 + some(40);
    let input = source(moving ? 2 + some(5) : 1), from = "png";
    // Results from photos and lossy pictures can be made in another way.
    if (!moving && some(2)) {
        from = one(["jpeg", "webp"]);
        input = Buffer.from((await convert(input, { format: from, quality: 1 + some(99) })).data);
    }
    const { data } = await convert(input, options);
    names.push(join(folder, String(jobs.length)));
    jobs.push({ from, options, input, data });
    writeFileSync(names.at(-1), data);
}
const found = [];
for (let i = 0; i < count; i += 100)
    found.push(...execFileSync(show, ["--strict", ...names.slice(i, i + 100)], { encoding: "utf8", maxBuffer: 1 << 26 }).trim().split("\n"));
const wrong = new Map();
found.forEach((line, i) => {
    if (line !== "{}") wrong.set(line, [...wrong.get(line) ?? [], jobs[i]]);
});
for (const [line, some] of wrong) {
    const { from, options, input, data } = some[0];
    console.log(`${some.length} results: ${line}, for example ${from} with ${JSON.stringify(options)}: ${Buffer.from(data).toString("hex").slice(0, 300)}`);
    writeFileSync(join(folder, "source"), input);
    writeFileSync(join(folder, "result"), data);
}
console.log(`${count} results, ${count - [...wrong.values()].flat().length} of them keep all rules`);
process.exitCode = wrong.size ? 1 : 0;
