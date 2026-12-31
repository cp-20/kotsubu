// Animations with a few pixels less or more than the limit: our package reads exactly those that the definition in
// native/proofs/Spec/Limits.lean allows. And countFrames(), which other tests use, counts like that definition.
import assert from "node:assert/strict";
import { isDeepStrictEqual } from "node:util";
import { metadata } from "../../../dist/node.mjs";
import { countFrames, flatMovie } from "../../../test/inputs.mjs";
import { counts, each, sure } from "./programs.mjs";
import { chance } from "./sources.mjs";

const most = 2 ** 29, { some } = chance(1), kinds = Object.entries(flatMovie);
// Any small rectangle. WebP files only have even places, and nothing that comes back. `often` in 8 times,
// it goes away, and then it counts together with the next one.
const small = (w, h, kind, often = 1) => {
    const x = 2 * some(w >> 1), y = 2 * some(h >> 1);
    return { x, y, w: 1 + some(Math.min(40, w - x)), h: 1 + some(Math.min(40, h - y)), gone: some(8) < often ? 1 + (kind !== "webp" && some(2)) : 0 };
};

// The first frame of a PNG file is always whole.
const first = (w, h, kind) => ({ ...small(w, h, kind), ...kind === "png" ? { x: 0, y: 0, w, h } : {} });

// Small files, for the numbers alone
const movies = [];
for (let i = 0; i < 600; i++) {
    const [kind, make] = kinds[i % 3], w = 2 + some(60), h = 2 + some(60), frames = [first(w, h, kind), ...Array.from({ length: 1 + some(6) }, () => small(w, h, kind))];
    const [W, H] = [w, h].map(side => Math.floor((2 * side + 2) / 3));
    movies.push({ file: make(w, h, frames), want: countFrames(w, h, W, H, frames), text: `${kind}, ${w} × ${h}, ${JSON.stringify(frames)}` });
}
(await counts(movies.map(({ file }) => file))).forEach((found, i) => assert(isDeepStrictEqual(found, movies[i].want), `${movies[i].text}: ${JSON.stringify(found)}, not ${movies[i].want}`));

// Large ones on both sides of the limit
const cases = [];
for (let i = 0; i < 24; i++) {
    const [kind, make] = kinds[i % 3], w = 1300 + some(140), h = 1300 + some(140), frames = [{ ...first(w, h, kind), gone: 0 }], total = frames => countFrames(w, h, w, h, frames)[0], share = Math.floor(w * h / 16);
    for (let next; next = small(w, h, kind, 7), total([...frames, next]) + share < most;) frames.push(next);
    assert(frames.length < 2000, String(frames.length));
    // The last one doesn't count with the place of another one.
    frames.at(-1).gone = 0;
    for (const more of [-1, 0, 1, 2 + some(1000)]) {
        // A rectangle with just the right number of pixels, if there is one
        const area = most + more - total(frames) - share;
        let left = 0;
        while (left < w && !(area % (w - left) === 0 && area / (w - left) <= h)) left++;
        if (left === w || area + share > w * h) continue;
        const all = [...frames, { x: 0, y: 0, w: w - left, h: area / (w - left) }];
        assert.equal(total(all), most + more);
        cases.push({ file: make(w, h, all), fits: more <= 0, text: `${kind}, ${w} × ${h}, ${all.length} frames, ${more} above the limit` });
    }
}
assert(cases.filter(({ fits }) => fits).length > 10 && cases.filter(({ fits }) => !fits).length > 10);
const [right, own] = await Promise.all([sure(cases.map(({ file }) => file)), each(cases, ({ file }) => metadata(file).then(() => true, error => error.code === "LIMIT_EXCEEDED" ? false : error.code))]);
cases.forEach(({ fits, text }, i) => {
    assert.equal(right[i], fits, `${text}: the definition says ${right[i]}`);
    assert.equal(own[i], fits, `${text}: our package says ${own[i]}`);
});
console.log(`${movies.length} animations count right, and ${cases.length} near the limit are read or refused as they should be`);
