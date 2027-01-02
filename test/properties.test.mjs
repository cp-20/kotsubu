// Is what properties/properties.mjs says true for thousands of pictures, files and options? A longer search with other numbers is `node test/properties/run.mjs --seconds 1800 --seed N`.
// When it finds something, it prints the smallest example as a line for properties/examples.mjs.
import assert from "node:assert/strict";
import { test } from "node:test";
import { engineOf } from "./properties/engine.mjs";
import examples from "./properties/examples.mjs";
import { properties, stepOf } from "./properties/properties.mjs";
import { search } from "./properties/run.mjs";
import { exampleOf, lineOf, pixelsOf, shrink, textOf } from "./properties/shrink.mjs";

for (const name of Object.keys(properties)) test(`${name}: true for all examples`, async () => {
    const { failed, made } = await search({ only: name, count: { laced: 40, upside: 30, efforts: 60, kinds: 100, again: 60, exact: 3000, moving: 900, samples: 900, unwaved: 200, hidden: 3000, unused: 500, profiles: 800, squares: 1200, smallest: 1200, alike: 1200, smaller: 1200, photos: 500, rare: 400, lossy: 800, film: 700, leftover: 1000, touched: 200, coded: 150, drawn: 600, variables: 600, recorded: 3, large: 4, sized: 60, reduced: 60, dressed: 300, played: 100, fresh: 600, shadow: 400 }[name], seconds: 120 });
    assert(made > 2, `only ${made} examples`);
    assert.equal(failed.map(({ number, why, line }) => `example ${number}: ${why}\n${line}`).join("\n"), "");
});

test("an example that fails gets as small as it can", async () => {
    // As if a red pixel next to a transparent one were a mistake
    const pixels = Uint32Array.from({ length: 400 }, (_, i) => 0xff000000 + i * 77);
    pixels[333] = 0xff0000ff, pixels[334] = 0x00123456;
    const fails = ({ frames: [{ pixels }] }) => pixels.some((p, i) => p === 0xff0000ff && pixels[i + 1] < 0x1000000) ? "found" : undefined;
    const { example } = await shrink({ w: 20, h: 20, frames: [{ x: 0, y: 0, w: 20, h: 20, pixels }], source: { kind: "gif", interlaced: true }, options: { quality: 100, width: 7 } }, fails);
    assert.deepEqual([example.w, example.h, textOf(example.frames[0].pixels), example.source, example.options], [2, 1, "ff0000ff 0", { kind: "png" }, {}]);
    for (const text of ["ff000000*3 0", "0 ff000001+10001*7 ff123456-1*4 1"]) assert.equal(textOf(pixelsOf(text)), text);
    assert.deepEqual(pixelsOf("5 ff000000+10*3 0"), Uint32Array.of(5, 0xff000000, 0xff000010, 0xff000020, 0));
    assert.match(lineOf("exact", example), /^\["exact", \{w: 2, h: 1, frames: \[\{x: 0, y: 0, w: 2, h: 1, pixels: "ff0000ff 0"\}\], source: \{kind: "png"\}, options: \{\}\}\],$/);
});

test("each limit comes from a number", () => {
    // An example loses its options while it gets smaller. Then the module uses quality 90.
    assert.equal(stepOf(), 14);
    assert.deepEqual([99, 95, 90, 80, 50, 10].map(stepOf), [4, 8, 14, 25, 44, 104]);
    for (const quality of [NaN, null, "x", 0, 101]) assert.throws(() => stepOf(quality), TypeError);
});

for (const [name, example] of examples) test(`${name}: ${JSON.stringify(example.options)} for ${example.w} × ${example.h} pixels`, async () => properties[name].holds(exampleOf(example), await engineOf()));
