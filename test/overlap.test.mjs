import assert from "node:assert/strict";
import { test } from "node:test";
import { convert, metadata, optimize } from "kotsubu";
import * as lite from "kotsubu/lite";
import { createAPI } from "../dist/api.mjs";
import { codec } from "../dist/engine/node.mjs";
import rasterFactory from "../dist/wasm/raster.mjs";
import { movie, png, stream } from "./inputs.mjs";
import { source } from "./memory-cases.mjs";

const bounds = { width: 64, height: 53 };
const image = png(320, 192, true);

test("many calls can start together before the first module has loaded", async () => {
    let loads = 0;
    const api = createAPI({ core: codec("raster", options => {
        loads++;
        return rasterFactory(options);
    }) });
    const requests = Array.from({ length: 96 }, (_, i) => {
        const name = ["convert", "optimize", "metadata"][i % 3];
        const file = i % 2 ? movie() : image;
        const options = { width: 1 + i % 31, height: 1 + i % 37 };
        return { name, file, options };
    });
    const batch = () => Promise.all(requests.map(({ name, file, options }) => api[name](file, options)));
    const first = await batch();
    assert.equal(loads, 1);
    assert.equal(await api.warmUp(), undefined);
    assert.deepEqual(await batch(), first);
    for (const [i, { name, file, options }] of requests.entries())
        assert.deepEqual(first[i], await lite[name](file, options));
});

test("a conversion that needs a retry keeps its own memory status", async () => {
    // This APNG fits into 64 MiB on the second attempt. A small conversion
    // finishes in the same instance before either caller resumes.
    const file = source("fullDeepMovie", 1448, 1448), options = { width: 1447, quality: 100 };
    const before = await convert(movie());
    const [small, large] = await Promise.all([convert(movie()), convert(file, options)]);
    assert.deepEqual(small, before);
    const { width, height, frames } = await metadata(large.data);
    assert.deepEqual([width, height, frames], [1447, 1447, 3]);
    const [, best] = await Promise.all([convert(movie()), optimize(file, options)]);
    assert.equal(best.action, "encoded");
    assert.deepEqual(best, large);
});

test("an exhausted instance cannot come back from another pending load", async () => {
    // Make only the first instance refuse the block for this image.
    let instances = 0, reused = false;
    const api = createAPI({ core: codec("raster", async options => {
        const v = await rasterFactory(options);
        if (++instances === 1) {
            const allocate = v._malloc;
            let refused = false;
            v._malloc = n => {
                if (refused) reused = true;
                if (n !== image.length) return allocate(n);
                refused = true;
                return 0;
            };
            v._exhausted = () => refused;
        }
        return v;
    }) });
    const results = await Promise.all([api.convert(image, bounds), api.convert(movie()), api.metadata(movie())]);
    assert.deepEqual(results.map(item => item.frames), [1, 3, 3]);
    assert(!reused);
    assert.equal(instances, 2);
});

test("module failures have a stable error and the next call can load a new instance", async () => {
    for (const stage of ["load", "convert"]) {
        const cause = new Error(stage);
        let instances = 0;
        const api = createAPI({ core: codec("raster", async options => {
            if (++instances !== 1) return rasterFactory(options);
            if (stage === "load") throw cause;
            const v = await rasterFactory(options);
            v._proxy_convert = () => { throw cause; };
            return v;
        }) });
        await assert.rejects(api.convert(movie()), { name: "KotsubuError", code: "CODEC_ERROR", cause });
        assert.equal((await api.metadata(movie())).frames, 3);
        assert.equal(instances, 2);
    }
});

// Leave a stream waiting for the rest of the file.
function pause(api) {
    const ready = Promise.withResolvers();
    let controller;
    const body = new ReadableStream({
        start(c) {
            controller = c;
            c.enqueue(image.subarray(0, 16384));
            c.enqueue(image.subarray(16384, 32768));
        },
        pull() { ready.resolve(); },
    }, { highWaterMark: 0 });
    const result = api.optimize(body, bounds);
    return {
        body, result, ready: ready.promise,
        finish() { controller.enqueue(image.subarray(32768)); controller.close(); },
        fail(error) { controller.error(error); },
    };
}

test("a suspended or disconnected stream never blocks later requests", async () => {
    let instances = 0;
    const api = createAPI({ core: codec("raster", options => {
        instances++;
        return rasterFactory(options);
    }) });
    const expected = await api.optimize(image, bounds);
    const slow = pause(api), other = pause(api);
    await Promise.all([slow.ready, other.ready]);
    const first = await api.convert(movie());
    const jobs = Array.from({ length: 24 }, (_, i) => i % 3 === 0
        ? api.optimize(stream(image, 8192), bounds) : api.convert(stream(movie(), 2)));
    const results = await Promise.all([...jobs, api.warmUp(), api.warmUp()]);
    for (let i = 0; i < jobs.length; i++) assert.deepEqual(results[i], i % 3 === 0 ? expected : first);
    slow.finish();
    assert.deepEqual(await slow.result, expected);
    assert(!slow.body.locked);
    const lost = new Error("client disconnected");
    other.fail(lost);
    await assert.rejects(other.result, error => error === lost);
    assert(!other.body.locked);
    assert.deepEqual(await api.convert(movie()), first);
    // A stream that waits has no instance of its own.
    assert.equal(instances, 1);
});
