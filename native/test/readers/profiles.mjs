// JPEG and WebP can carry any bytes as a color profile. A result can only keep one whose table of tags fits.
import assert from "node:assert/strict";
import { convert } from "../../../dist/lite-node.mjs";
import { flat } from "../../../test/inputs.mjs";
import { defined } from "./programs.mjs";
import { icc as parts } from "./writers/jpeg.mjs";
import { anim, anmf, flags, icc, riff, vp8x } from "./writers/webp.mjs";

const jpeg = flat.jpeg(1, 1), picture = flat.webp(1, 1).subarray(12), frame = anmf([0, 0, 1, 1], 20, 2, picture);
const still = ["webp", "jpeg", "png"], files = [], wanted = [];
for (const tags of [0, 1, 2, 0x40000000]) {
    // There is room for exactly one entry of 12 bytes after the count.
    const chunk = icc(144, "RGB ", tags), profile = chunk.subarray(8);
    for (const [input, formats] of [
        [Buffer.concat([jpeg.subarray(0, 2), parts(profile, [1, 2], 2), jpeg.subarray(2)]), still],
        [riff(vp8x(flags.icc, 1, 1), chunk, picture), still],
        [riff(vp8x(flags.icc | flags.animation, 1, 1), chunk, anim(), frame, frame), ["webp"]],
    ]) {
        for (const format of formats) {
            files.push(Buffer.from((await convert(input, { format })).data));
            wanted.push(tags <= 1 ? [...profile] : null);
        }
    }
}
for (const answer of await defined(files, "--strict")) assert.deepEqual(answer, {});
assert.deepEqual((await defined(files)).map(movie => movie.profile), wanted);
console.log(`${files.length} results keep just the profiles whose table of tags fits`);
