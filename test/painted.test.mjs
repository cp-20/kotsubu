// The same file for each value that unused memory has, for all formats that we write and read, see painted.mjs
import assert from "node:assert/strict";
import { after, test } from "node:test";
import { animated } from "./inputs.mjs";
import { picture } from "./mixed.mjs";
import { paint, paintedResults, watch } from "./painted.mjs";
import { gifOf, random, randomGif } from "./screens.mjs";

watch();
const { convert: convertGiven, warmUp } = await import("kotsubu"), { wide } = await import("../native/test/wide.mjs"), convert = wide(convertGiven);
await warmUp({ format: "avif" });

const W = 120, H = 88, some = random(1);
const noise = Array.from({ length: W * H }, () => some(256)), clamp = v => Math.max(0, Math.min(255, Math.round(v)));
const pictures = {
    // Soft shapes with grain, so it isn't clear how many blocks are written best
    "photo": (x, y) => [0, 1, 2].map(c => clamp(128 + 70 * Math.sin((x * (c + 1) + 2 * y) / 19) * Math.cos((y - x) / 13) + (noise[y * W + x] - 128) / 9)).concat(255),
    // Its colors are all the same, so only the memory can make a difference to them.
    "gray photo": (x, y) => { const v = clamp(128 + 80 * Math.sin((x + 2 * y) / 11) * Math.cos((y - x) / 9) + (noise[y * W + x] - 128) / 7); return [v, v, v, 255]; },
    "drawing": (x, y) => (x - 60) ** 2 + (y - 40) ** 2 < 900 ? [220, 60, 40, 255] : y % 22 < 9 && noise[(y >> 1) * W + (x >> 1)] < 90 ? [30, 40, 60, 255] : [250, 251, 252, 255],
    "transparent picture": (x, y) => [clamp(x * 2), clamp(y * 3), noise[y * W + x] >> 2, clamp(255 * Math.sin((x + y) / 40) ** 2)],
};
const files = Object.fromEntries(Object.entries(pictures).map(([name, color]) => [name, picture(W, H, color)]));
const efforts = ["fast", "balanced", "small"], widths = [undefined, 77, 33];
const written = async (file, options) => Buffer.from((await convert(file, options)).data);

const gifFile = () => { const { w, h, colors, frames } = randomGif(some); return gifOf(w, h, colors, frames); };

let used = 0;
after(() => assert(used >= 2, "The memory of the writer of AVIF files wasn't found, so this says nothing."));
async function check(name, file, options) {
    const results = await paintedResults(() => written(file, options));
    used = Math.max(used, paint(0));
    assert(results.every(data => data.equals(results[0])), `${name} with ${JSON.stringify(options)}: ${results.map(data => data.length)} bytes`);
}

const outputs = {
    webp: [{ quality: 40 }, { quality: 75 }, { quality: 95 }, { lossless: true }, {}],
    jpeg: [{ quality: 40 }, { quality: 75 }, { quality: 95, colors: "fine" }],
    "baseline-jpeg": [{ quality: 75 }],
    png: [{}],
    avif: [30, 60, 85, 97].flatMap(quality => [{ quality }, { quality, colors: "simple" }]).concat({ quality: 100 }),
};
for (const [format, all] of Object.entries(outputs)) test(`${format} files don't depend on unused memory`, async () => {
    for (const effort of efforts) for (const more of all) for (const width of widths) for (const [name, file] of Object.entries(files))
        await check(name, file, { format, effort, width, ...more });
});

test("animations don't depend on unused memory", async () => {
    // A shape that moves over a photo, which then moves, too
    const at = i => (x, y) => (x - 30 - 7 * i) ** 2 + (y - 40) ** 2 < 300 ? [40, 90, 200, 255] : pictures.photo(i > 2 ? Math.min(W - 1, x + 3) : x, y);
    const moving = animated(W, H, await Promise.all([0, 1, 2, 3, 4].map(i => written(picture(W, H, at(i)), { quality: 90, format: "webp" }))));
    const movies = { "moving photo": moving, ...Object.fromEntries([...Array(8).keys()].map(i => [`GIF file ${i}`, gifFile()])) };
    const kinds = [{ format: "webp", quality: 70 }, { format: "webp", lossless: true }, { format: "avif", quality: 70 }, { format: "avif", quality: 60, colors: "simple" }, { format: "png" }];
    for (const effort of efforts) for (const width of widths) for (const more of kinds) for (const [name, file] of Object.entries(movies))
        await check(name, file, { effort, width, ...more });
});

test("what we read doesn't depend on unused memory", async () => {
    const inputs = {};
    const kinds = [{ format: "webp", quality: 80 }, { format: "webp", lossless: true }, { format: "jpeg", quality: 80 }, { format: "baseline-jpeg", quality: 80, colors: "fine" },
        { format: "avif", quality: 60 }, { format: "avif", quality: 85, colors: "simple", effort: "small" }, { format: "avif", quality: 100 }];
    for (const [name, file] of Object.entries(files)) for (const options of kinds) inputs[`${name} in a file with ${JSON.stringify(options)}`] = await written(file, options);
    for (const [name, file] of Object.entries(inputs)) for (const width of widths) await check(name, file, { format: "png", width });
});
