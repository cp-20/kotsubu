// Which instances stay after a conversion, and how much memory all of them have together
import assert from "node:assert/strict";
import { test } from "node:test";
import { createAPI } from "../dist/api.mjs";
import { instantiate } from "../dist/engine/instance.mjs";
import { jumps } from "../dist/engine/jumps.mjs";
import { modules } from "../dist/engine/modules.mjs";
import { codec } from "../dist/engine/node.mjs";
import { flat, png } from "./inputs.mjs";

const MiB = 2 ** 20, small = png(40, 30, true), large = png(1200, 1200, true), larger = flat.movie(2000, 1200, 3);
const avif = () => codec("avif", wasm => instantiate(wasm, jumps));

// Convert these one after another. Returns the instances of the common module, and which one each conversion had.
async function convertAll(...conversions) {
    const made = [], had = [];
    const api = createAPI({ avif: avif(), core: codec("raster", wasm => {
        made.push(instantiate(wasm));
        return made.at(-1);
    }) });
    for (const [file, options] of conversions) {
        await api.convert(file, options);
        had.push(made.length - 1);
    }
    return { made, had };
}

test("an instance that needed more than 20 MiB stays for the next pictures", async () => {
    const { made, had } = await convertAll([large, { quality: 100 }], [small], [large, { quality: 100 }], [small]);
    const size = made[0].HEAPU8.length / MiB;
    assert(size > 20 && size < 32, `The large picture leaves ${size} MiB, so this says nothing.`);
    assert.deepEqual(had, [0, 0, 0, 0]);
});

test("an instance with more than 32 MiB doesn't stay", async () => {
    const { made, had } = await convertAll([larger, { quality: 100 }], [small], [small]);
    assert(made[0].HEAPU8.length > 32 * MiB);
    assert.deepEqual(had, [0, 1, 1]);
});

test("the module for AVIF stays after a still picture, but not with more than 16 MiB", async () => {
    const made = [], api = createAPI({ core: codec("raster"), avif: codec("avif", wasm => {
        made.push(instantiate(wasm, jumps));
        return made.at(-1);
    }) });
    const had = [];
    for (const [file, options] of [[small, {}], [large, { width: 1000 }], [small, {}], [flat.movie(400, 400, 3), {}], [small, {}], [small, {}]]) {
        await api.convert(file, { ...options, format: "avif" });
        had.push(made.length - 1);
    }
    assert(made[0].HEAPU8.length > 16 * MiB);
    assert.deepEqual(had, [0, 0, 0, 0, 1, 1]);
});

test("the module for AVIF doesn't work next to a large instance", async () => {
    const { data } = await createAPI({ core: codec("raster"), avif: avif() }).convert(small, { format: "avif" });
    // To write a file and to read one
    for (const next of [[small, { format: "avif" }], [data]]) {
        const { made, had } = await convertAll([large, { quality: 100 }], next, [small]);
        assert(made[0].HEAPU8.length > 20 * MiB);
        assert.deepEqual(had, [0, 1, 1]);
    }
});

// All orders of four steps, with instances that only have a size and grow as far as they can. This knows the size of a module
// that waits, because then a factory that refuses isn't asked. Asking for the one for AVIF can take a large common one away.
test("all instances together never have more memory than these sums", async () => {
    const most = { core: 64, avif: 64, heic: 48 }, sums = { "one conversion": 0, "with AVIF": 0, "with HEIC": 0, "nobody works": 0 };
    let refuse, pool;
    const make = () => {
        if (refuse) throw new Error("nothing waits");
        return { HEAPU8: { byteLength: 3 * MiB }, _exhausted: () => 0 };
    };
    const size = v => (v?.HEAPU8.byteLength ?? 0) / MiB;
    function grow(v, to) {
        v.HEAPU8.byteLength = Math.max(v.HEAPU8.byteLength, to * MiB);
        return size(v);
    }
    const count = (kind, sum) => sums[kind] = Math.max(sums[kind], sum);
    async function waiting(name) {
        refuse = true;
        const v = await pool.use([name], found => found[name]).catch(() => undefined);
        refuse = false;
        return size(v);
    }
    const work = to => pool.use(["core"], ({ core }) => grow(core, to));
    // Read with the common module, and write with another one, which grows, too
    const write = (to, and) => async () => {
        await work(to);
        const own = await pool.use(["avif"], ({ avif }) => grow(avif, and));
        count("with AVIF", await waiting("core") + own);
    };
    // The other module reads, and gives its pixels to the common one. This is the sum when they start. The memory for the result comes on top of it.
    const read = (name, kind) => async () => {
        const all = await pool.use(["core", name], found => size(found.core) + grow(found[name], most[name]));
        count(kind, all + (name === "avif" ? 0 : await waiting("avif")));
    };
    const steps = [
        ...[3, 16, 20, 32, 33, 64].map(to => () => work(to)), write(3, 16), write(20, 17), write(64, 64), read("avif", "with AVIF"), read("heic", "with HEIC"),
    ];
    for (let order = 0; order < steps.length ** 4; order++) {
        pool = modules({ core: make, avif: make, heic: make });
        for (let i = 0, rest = order; i < 4; i++, rest = Math.floor(rest / steps.length)) {
            await steps[rest % steps.length]();
            pool.done();
        }
        const core = await waiting("core"), avif = await waiting("avif");
        count("nobody works", core + avif);
        // The next one can need everything.
        count("one conversion", most.core + avif);
    }
    // The limit for instances that stay only changes the last one.
    assert.deepEqual(sums, { "one conversion": 64 + 16, "with AVIF": 16 + 64, "with HEIC": 16 + 16 + 48, "nobody works": 32 + 16 });
});
