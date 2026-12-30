// Which instances stay after a conversion, and how much memory all of them have together
import assert from "node:assert/strict";
import { test } from "node:test";
import { createAPI } from "../dist/api.mjs";
import { instantiate } from "../dist/engine/instance.mjs";
import { jumps } from "../dist/engine/jumps.mjs";
import { modules } from "../dist/engine/modules.mjs";
import { codec } from "../dist/engine/node.mjs";
import { core } from "./engine.mjs";
import { flat, heic, png } from "./inputs.mjs";

const MiB = 2 ** 20, small = png(40, 30, true), large = png(1200, 1200, true), larger = flat.movie(2000, 1200, 3);
const forAvif = () => ({ avif: codec("avif-write"), avifRead: codec("avif-read"), avifLibrary: codec("avif-library", wasm => instantiate(wasm, jumps)) });

// Convert these one after another. Returns the instances of the common module, and which one each conversion had.
async function convertAll(...conversions) {
    const made = [], had = [];
    const api = createAPI({ ...forAvif(), core: core(create => {
        made.push(create());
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

test("the module that writes AVIF stays, and the library only comes to read an animation", async () => {
    const counts = { avif: 0, avifRead: 0, avifLibrary: 0 }, had = [], api = createAPI({ core: core(), ...Object.fromEntries(Object.entries(forAvif()).map(([name, make]) => [name, () => {
        const v = make();
        if (!(v instanceof Promise)) counts[name]++;
        return v;
    }])) });
    const { data } = await api.convert(small, { format: "avif" }), { data: movie } = await api.convert(flat.movie(40, 40, 3), { format: "avif" });
    for (const [file, options] of [[large, { width: 1000 }], [small, {}], [data, {}], [flat.movie(400, 400, 3), {}], [small, {}], [movie, {}], [small, {}], [movie, {}]]) {
        await api.convert(file, { ...options, format: "avif" });
        had.push(Object.values(counts).join(" "));
    }
    // The library can take 64 MiB, so nothing else waits next to it. The module that writes comes back when the library has found an animation.
    assert.deepEqual(had, ["1 0 0", "1 0 0", "1 1 0", "1 1 0", "1 1 0", "2 1 1", "2 1 1", "3 2 2"]);
});

test("the modules for AVIF don't work next to a large instance", async () => {
    const { data } = await createAPI({ core: core(), ...forAvif() }).convert(small, { format: "avif" });
    // To write a file, the common module works first. To read one, both work together.
    for (const [next, expected] of [[[small, { format: "avif" }], [0, 0, 1]], [[data], [0, 1, 1]]]) {
        const { made, had } = await convertAll([large, { quality: 100 }], next, [small]);
        assert(made[0].HEAPU8.length > 20 * MiB);
        assert.deepEqual(had, expected);
    }
});

// The Go package has only the common module, and its tests compare it with such an API.
test("without a list, an API has the formats of its modules", async () => {
    const { data: avif } = await createAPI({ core: core(), ...forAvif() }).convert(small, { format: "avif" }), api = createAPI({ core: core() });
    const calls = [["convert", small, { format: "avif" }], ...[avif, heic].flatMap(file => [["convert", file], ["metadata", file], ["optimize", file, { format: "svg" }]])];
    for (const [name, ...input] of calls) await assert.rejects(api[name](...input), { code: "UNSUPPORTED_FORMAT" });
    assert.equal((await api.convert(small)).format, "webp");
});

// All orders of four steps, with instances that only have a size and grow as far as they can. This knows the size of a module
// that waits, because then a factory that refuses isn't asked. Asking for the one for AVIF can take a large common one away.
test("all instances together never have more memory than these sums", async () => {
    const most = { core: 64, avif: 64, avifRead: 64, avifLibrary: 64, heic: 48 }, sums = { "one conversion": 0, "with AVIF": 0, "with HEIC": 0, "nobody works": 0 };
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
        count("with AVIF", await waiting("core") + await waiting("avifRead") + own);
    };
    // The other module reads, and gives its pixels to the common one. This is the sum when they start. The memory for the result comes on top of it.
    const read = (name, kind, to = most[name]) => async () => {
        const all = await pool.use(["core", name], found => size(found.core) + grow(found[name], to));
        count(kind, all + await waiting("avif") + (name === "avifRead" ? 0 : await waiting("avifRead")));
    };
    // From one animated AVIF file to another one, whose size has a limit for that
    const both = async () => count("with AVIF", await pool.use(["core", "avifLibrary", "avif"], found => size(found.core) + grow(found.avifLibrary, 64) + grow(found.avif, 16)) + await waiting("avifRead"));
    const steps = [
        ...[3, 16, 20, 32, 33, 64].map(to => () => work(to)), write(3, 16), write(20, 17), write(64, 64), read("avifRead", "with AVIF"), read("avifRead", "with AVIF", 16),
        read("avifLibrary", "with AVIF"), both, read("heic", "with HEIC"),
    ];
    for (let order = 0; order < steps.length ** 4; order++) {
        pool = modules({ core: make, avif: make, avifRead: make, avifLibrary: make, heic: make });
        for (let i = 0, rest = order; i < 4; i++, rest = Math.floor(rest / steps.length)) {
            await steps[rest % steps.length]();
            pool.done();
        }
        const core = await waiting("core"), avif = await waiting("avif") + await waiting("avifRead");
        count("nobody works", core + avif);
        // The next one can need everything.
        count("one conversion", most.core + avif);
    }
    // The limit for instances that stay only changes the last one.
    assert.deepEqual(sums, { "one conversion": 64 + 16 + 16, "with AVIF": 16 + 16 + 64, "with HEIC": 16 + 48, "nobody works": 32 + 16 + 16 });
});
