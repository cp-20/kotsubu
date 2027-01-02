// What <Image> of Astro says, as options of convert(). scripts/test-sites.mjs tries websites with real versions of Astro.
import assert from "node:assert/strict";
import { test } from "node:test";
import { patiently } from "../dist/engine/options.mjs";
import { different, ending, options, position, stays } from "../dist/frameworks/astro/shared.mjs";

test("positions of CSS and sharp", () => {
    for (const [text, x, y] of [
        ["center", .5, .5], ["top", .5, 0], ["bottom", .5, 1], ["left", 0, .5], ["right", 1, .5], ["30%", .3, .5], ["left top", 0, 0], ["top left", 0, 0], ["bottom right", 1, 1], ["center top", .5, 0], ["top center", .5, 0],
        ["right center", 1, .5], ["center right", 1, .5], ["50% 30%", .5, .3], ["0% 100%", 0, 1], ["left 30%", 0, .3], ["30% top", .3, 0], ["12.5% center", .125, .5], [" Right  TOP ", 1, 0], ["north", .5, 0], ["southwest", 0, 1], ["centre", .5, .5],
    ]) assert.deepEqual(position(text), { x, y }, text);
    for (const text of ["attention", "entropy", "", "10px 20px", "left left", "top bottom", "left 30% top", "120%", "-5% 5%", "constructor", "right 10px top 5px", "center center center"]) assert.equal(position(text), undefined, text);
});

test("options", () => {
    const size = { width: 300, height: 100 };
    for (const [asked, right, usual] of [
        [{ width: 300, format: "webp" }, { width: 300, format: "webp" }], [{ ...size, format: "jpg" }, { ...size, fit: "cover", format: "jpeg" }], [{ ...size, fit: "cover", position: "top" }, { ...size, fit: "cover", position: { x: .5, y: 0 } }],
        [{ ...size, fit: "contain", position: "top" }, size], [{ width: 300, fit: "cover", position: "top" }, { width: 300 }], [{ ...size, position: "attention" }, { ...size, fit: "cover" }],
        [{ quality: "high" }, { quality: 80 }], [{ quality: "max" }, { quality: 100 }], [{ quality: "55" }, { quality: 55 }], [{ quality: null }, {}], [{ quality: "no" }, {}], [{ quality: "constructor" }, {}],
        [{}, { quality: 70, effort: "fast" }, { quality: 70, effort: "fast" }], [{ quality: 20 }, { quality: 20 }, { quality: 70 }],
    ]) assert.deepEqual(options(asked, usual), patiently(right), JSON.stringify(asked));
});

test("whatever looks different from what somebody asks for is said", () => {
    const size = { width: 300, height: 100 }, count = asked => [...different(asked)].length;
    for (const asked of [{ ...size, fit: "fill" }, { ...size, fit: "outside" }, { ...size, fit: "no" }, { ...size, position: "attention" }, { ...size, fit: "cover", position: "10px 5px" }, { background: "red" }]) assert.equal(count(asked), 1, JSON.stringify(asked));
    for (const asked of [{}, size, { ...size, fit: "none" }, { ...size, fit: "contain", position: "attention" }, { ...size, fit: "cover", position: "50% 30%" }, { width: 300, fit: "fill" }, { ...size, fit: "scale-down" }]) assert.equal(count(asked), 0, JSON.stringify(asked));
});

test("files that stay", () => {
    assert.deepEqual(["/a/b.JPG?x=1.png", "https://a.example/b.webp#c", "/a"].map(ending), ["jpg", "webp", ""]);
    assert.deepEqual([stays("svg", "/a.svg"), stays("gif", "/a.gif"), stays("gif", "/a.png"), stays("webp", "/a.gif"), stays(undefined, "/a.svg")], [true, true, false, false, false]);
});
