import assert from "node:assert/strict";
import { test } from "node:test";
import { distance, ratio, writers } from "./quality.mjs";

test("bytes at the same quality of made-up curves", () => {
    const curve = [[1000, 50, 3], [2000, 70, 2], [4000, 90, 1]], part = (list, by) => list.map(([bytes, ...scores]) => [bytes * by, ...scores]), close = (a, b) => assert(Math.abs(a - b) < 1e-9, `${a} instead of ${b}`);
    const up = p => p[1], down = p => -p[2];
    for (const score of [up, down]) close(ratio(part(curve, .8), curve, score), .8);
    // Only the scores count that both reach, in any order, and settings with other scores change nothing.
    close(ratio(part([[1000 * Math.SQRT2, 60], [2000 * Math.SQRT2, 80]], .8), [...curve].reverse(), up), .8);
    assert.equal(ratio([[100, 10], [200, 20]], curve, up), null);
    // The last two are equally good, so the line ends at the smaller one.
    close(ratio([[1000, 50], [2000, 70], [2000 * Math.SQRT2, 90], [4000, 90]], curve, up), 2 ** -.125);
});

test("pixels without loss may only differ where nobody sees it", () => {
    const picture = (...data) => ({ info: { width: data.length / 4, height: 1 }, data });
    assert.equal(distance(picture(9, 9, 9, 255), picture(9, 9, 9, 255)), 0);
    assert.equal(distance(picture(9, 9, 9, 255), picture(9, 11, 9, 255)), 2);
    assert.equal(distance(picture(0, 0, 0, 0), picture(255, 255, 255, 0)), 0);
    assert.equal(distance(picture(0, 0, 0, 1), picture(255, 0, 0, 1)), 1);
    assert.equal(distance(picture(0, 0, 0, 1), picture(0, 0, 0, 2)), Infinity);
    assert.equal(distance(picture(0, 0, 0, 1), picture(0, 0, 0, 1, 0, 0, 0, 1)), Infinity);
});

test("our bytes at the same quality, as quartiles of all pictures", () => {
    const theirs = [[1000, 50, 3], [2000, 70, 2], [4000, 90, 1]], lossy = by => ({ kotsubu: theirs.map(([bytes, ...scores]) => [bytes * by, ...scores]), other: theirs });
    const row = (by, lossless) => ({ webp: lossy(by), jpeg: lossy(.75), png: { kotsubu: [600, true], other: [1000, true] }, lossless: { kotsubu: [500, true], other: lossless } });
    // A file without losses that has other pixels is null, and doesn't count.
    assert.deepEqual(writers([row(.7, [1000, true]), row(.8, null), row(1.1, [1000, true])]), { count: 3, webp: [-.25, -.2, -.05], jpeg: [-.25, -.25, -.25], png: [-.4, -.4, -.4], lossless: [-.5, -.5, -.5] });
});
