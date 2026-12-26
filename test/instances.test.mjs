// Which instances stay after a conversion, and how much memory all of them have together
import assert from "node:assert/strict";
import { test } from "node:test";
import { createAPI } from "../dist/api.mjs";
import { codec } from "../dist/engine/node.mjs";
import { modules } from "../dist/engine/modules.mjs";
import avifFactory from "../dist/wasm/avif.mjs";
import rasterFactory from "../dist/wasm/raster.mjs";
import { flat, png } from "./inputs.mjs";

const MiB = 2 ** 20, small = png(40, 30, true), large = png(1200, 1200, true), larger = flat.movie(2000, 1200, 3);

// Convert these one after another. Returns the instances of the common module, and which one each conversion had.
async function convertAll(...conversions) {
    const load = codec("raster", rasterFactory), made = [], had = [];
    const api = createAPI({ avif: codec("avif", avifFactory), core: async separate => {
        const v = await load(separate);
        if (v) made.push(v);
        return v;
    } });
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

test("the module for AVIF doesn't work next to a large instance", async () => {
    const { data } = await createAPI({ core: codec("raster", rasterFactory), avif: codec("avif", avifFactory) }).convert(small, { format: "avif" });
    // To write a file and to read one
    for (const next of [[small, { format: "avif" }], [data]]) {
        const { made, had } = await convertAll([large, { quality: 100 }], next, [small]);
        assert(made[0].HEAPU8.length > 20 * MiB);
        assert.deepEqual(had, [0, 1, 1]);
    }
});

// All orders of four steps, with instances that only have a size and grow as far as they can. This knows the size of the common module
// that waits, because then a factory that refuses isn't asked.
test("all instances together never have more memory than these sums", async () => {
    const most = { core: 64, avif: 64, heic: 48 }, sums = { "one conversion": 0, "with AVIF": 0, "with HEIC": 0, "nobody works": 0 };
    let refuse, pool, stream;
    const make = async () => {
        if (refuse) throw new Error("nothing waits");
        return { HEAPU8: { byteLength: 3 * MiB }, _exhausted: () => 0 };
    };
    const size = v => (v?.HEAPU8.byteLength ?? 0) / MiB;
    function grow(v, to) {
        v.HEAPU8.byteLength = Math.max(v.HEAPU8.byteLength, to * MiB);
        return size(v);
    }
    const count = (kind, sum) => sums[kind] = Math.max(sums[kind], sum + size(stream?.core));
    async function waiting() {
        refuse = true;
        const v = await pool.use(["core"], ({ core }) => core).catch(() => undefined);
        refuse = false;
        return size(v);
    }
    const work = to => pool.use(["core"], ({ core }) => count("one conversion", grow(core, to)));
    // Read with the common module, and write with another one
    const write = to => async () => {
        await work(to);
        await pool.use(["avif"], () => {});
        count("with AVIF", await waiting() + most.avif);
    };
    // The other module reads, and gives its pixels to the common one. This is the sum when they start. The memory for the result comes on top of it.
    const read = (name, kind) => () => pool.use(["core", name], ({ core }) => count(kind, size(core) + most[name]));
    const steps = [
        ...[3, 16, 20, 32, 33, 64].map(to => () => work(to)), write(3), write(20), write(64), read("avif", "with AVIF"), read("heic", "with HEIC"),
        async () => stream ??= await pool.take(),
        async () => stream && pool.resume(stream, core => grow(core, 20)),
        async () => stream && pool.resume(stream, core => grow(core, 64)),
        async () => { if (stream) pool.release(stream); stream = undefined; },
    ];
    for (let order = 0; order < steps.length ** 4; order++) {
        pool = modules({ core: make, avif: make, heic: make });
        stream = undefined;
        for (let i = 0, rest = order; i < 4; i++, rest = Math.floor(rest / steps.length)) {
            await steps[rest % steps.length]();
            pool.done();
            count("nobody works", await waiting());
        }
    }
    // A stream has up to 64 MiB of each sum. The limit for instances that stay only changes the last one.
    assert.deepEqual(sums, { "one conversion": 64 + 64, "with AVIF": 64 + 16 + 64, "with HEIC": 64 + 16 + 48, "nobody works": 64 + 32 });
});
