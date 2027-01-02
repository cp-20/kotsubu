// Do the results of the built package keep all rules of their formats, as native/proofs/Spec/Strict.lean
// has them? Readers are often less strict: node results.mjs [COUNT [SEED]]
import { execFileSync } from "node:child_process";
import { mkdirSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { convert as convertGiven } from "../../../dist/lite-node.mjs";
import { chance, gifFile, movie, pngFile } from "./sources.mjs";
import { wide } from "../wide.mjs";
const convert = wide(convertGiven);

const [count = 1500, first = 1] = process.argv.slice(2).map(Number);
const build = new URL("../../../build/", import.meta.url).pathname, show = build + "native/lake/bin/show", folder = build + "readers/results";

const random = chance(first), { some, one } = random;
const names = [], jobs = [];
rmSync(folder, { recursive: true, force: true });
mkdirSync(folder, { recursive: true });

// Four pixels change and four stay. With at least 64 unchanged squares the
// encoder can write a mask. In a single row every byte of it is the same.
function stripes(w, h) {
    const frame = pixels => ({ w, h, x: 0, y: 0, pixels, delay: 2, unit: 100, gone: 0 });
    const white = Buffer.alloc(4 * w * h, 255), black = Buffer.from(white);
    for (let i = 0; i < w * h; i++)
        if (!(i % w & 4)) black.fill(0, 4 * i, 4 * i + 3);
    return gifFile({ w, h, frames: [frame(white), frame(black)], plays: 0, shared: true });
}

async function example(i) {
    if (i % 100 === 0) {
        const input = i ? stripes(512 + 8 * some(64) + 1 + some(4), 1 + some(4)) : stripes(516, 1);
        return { from: "gif", options: { format: "webp", quality: 80 }, input };
    }
    const moving = !some(3);
    const options = { format: one(["webp", "webp", "png", ...moving ? [] : ["jpeg", "baseline-jpeg"]]), quality: one([1 + some(100), 80, 90, 100]), effort: one(["balanced", "fast", "small"]) };
    if (!some(3)) options.width = 1 + some(40);
    let input = pngFile(movie(random, moving ? 2 + some(5) : 1)), from = "png";
    // GIF files have a way of their own.
    if (moving && some(3)) {
        from = "gif";
        input = gifFile(movie(random, 2 + some(5), { simple: true }));
    }
    // Results from photos and lossy pictures can be made in another way.
    if (!moving && some(2)) {
        from = one(["jpeg", "webp"]);
        input = Buffer.from((await convert(input, { format: from, quality: 1 + some(99) })).data);
    }
    return { from, options, input };
}

while (jobs.length < count) {
    const { from, options, input } = await example(jobs.length);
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
