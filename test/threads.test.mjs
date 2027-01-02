// The functions of kotsubu/nodejs work in threads, and several of these decode a photo of a phone together. Nobody can tell that from the results.
import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { promisify } from "node:util";
import test from "node:test";
import sharp from "sharp";
import * as plain from "../dist/node.mjs";
import { codec, create } from "../dist/engine/node.mjs";
import { team } from "../dist/engine/team.mjs";
import { works } from "../dist/engine/works.mjs";
import all from "../dist/parts/node/all.mjs";
import * as threaded from "../dist/nodejs.mjs";
import { heic, phone as photo } from "./inputs.mjs";
import { rotated } from "../native/test/readers/writers/heif.mjs";

const noise = await sharp({ create: { width: 300, height: 200, channels: 3, background: "#456", noise: { type: "gaussian", mean: 100, sigma: 40 } } }).png().toBuffer();
const outcome = async (api, operation, input, options) => { try { return await api[operation](input, options); } catch (error) { return [error.name, error.code, error.message]; } };

test("the same results and errors as without threads", async () => {
    const turned = photo(rotated(1)), half = Buffer.from(turned).subarray(0, turned.length >> 1);
    for (const [input, options] of [
        [photo(), { width: 200 }], [photo(), { width: 700, format: "png" }], [turned, { width: 300, height: 100, fit: "cover", position: { x: 0.2, y: 0.9 } }], [turned, {}], [photo(), { height: 90, format: "avif" }],
        [heic, {}], [noise, { format: "avif", effort: "small" }], [noise, { width: 100, accept: "image/avif,image/webp" }], [half, { width: 100 }], [new Uint8Array(50), {}], [noise, { width: 0 }], ["text", {}], [undefined, {}],
    ]) for (const operation of ["convert", "optimize", "metadata"]) {
        const some = operation === "metadata" ? (({ width, height, fit, position }) => ({ width, height, fit, position }))(options) : options;
        assert.deepEqual(await outcome(threaded, operation, input, some), await outcome(plain, operation, input, some), `${operation} ${JSON.stringify(some)}`);
    }
    for (const input of [photo(), noise, half]) assert.deepEqual(await outcome(threaded, "placeholder", input, { width: 300 }), await outcome(plain, "placeholder", input, { width: 300 }));
    await threaded.warmUp({ format: "avif" });
    await assert.rejects(threaded.warmUp({ width: 5 }), { code: "INVALID_OPTIONS" });
    await assert.rejects(threaded.convert(noise, { width: 5, more: () => {} }), { code: "INVALID_OPTIONS" });
});

test("streams and files, and bytes stay with who has them", async () => {
    const right = (await plain.convert(noise)).data, large = Buffer.concat([Buffer.alloc(100), noise, Buffer.alloc(100)]), part = large.subarray(100, 100 + noise.length);
    for (const input of [new Blob([noise]), new Blob([noise]).stream(), part, new Uint8Array(noise), new Uint8Array(noise).buffer]) assert.deepEqual((await threaded.convert(input)).data, right);
    for (const api of [plain, threaded]) assert.deepEqual((await api.convert(new Blob([noise]))).data, right);
    assert.deepEqual(Buffer.from(part), noise);
    await assert.rejects(plain.convert(new Blob([new Uint8Array((32 << 20) + 1)])), { code: "LIMIT_EXCEEDED" });
});

test("many pictures at once, and the thread that asks stays free", async () => {
    const list = Array.from({ length: 24 }, (_, i) => i % 3 ? [noise, { width: 20 + i }] : [photo(), { width: 50 + i }]);
    let longest = 0, last = performance.now();
    const clock = setInterval(() => { longest = Math.max(longest, performance.now() - last); last = performance.now(); }, 1), got = await Promise.all(list.map(one => threaded.convert(...one)));
    clearInterval(clock);
    for (const [i, one] of list.entries()) assert.deepEqual(got[i].data, (await plain.convert(...one)).data);
    assert(longest < 100, `The thread stood still for ${longest} ms.`);
});

test("a process ends although its threads are still there", async () => {
    const { stdout } = await promisify(execFile)(process.execPath, ["--input-type=module", "-e", `
        import { convert } from ${JSON.stringify(new URL("../dist/nodejs.mjs", import.meta.url))};
        console.log((await convert(Buffer.from("${heic.toString("base64")}", "base64"))).width);`], { timeout: 8000 });
    assert.equal(stdout, "40\n");
});

// Threads that are functions of this process. Some of them end at any time, and then nobody hears from them again.
test("threads that end", async () => {
    const input = photo(), options = { width: 120 }, right = (await plain.convert(input, options)).data;
    let state = 7, ended = 0, made = 0, lost = 0;
    const random = n => (state = state * 48271 % 2147483647) % n;
    const start = ({ message, gone }) => {
        let here = true, left = random(2) ? Infinity : random(500);
        const answer = (...all) => setImmediate(() => { if (here) message(structuredClone(all[0])); }), take = works(answer, codec("heic"), share => create(all, share));
        return {
            send: value => setImmediate(() => {
                if (!here) return;
                if (left-- > 0) return take(value);
                here = false;
                ended++;
                gone(new Error("an end"));
            }), hold() {}, end: () => { here = false; },
        };
    };
    for (let round = 0; round < 12; round++) {
        const run = team(start, 1 + random(4), { grows: !!random(3) });
        for (const one of await Promise.allSettled(Array.from({ length: 1 + random(4) }, () => run({ input, options })))) {
            if (one.status === "fulfilled") { assert.deepEqual(one.value.data, right); made++; }
            else { assert.equal(one.reason.code, "CODEC_ERROR"); lost++; }
        }
    }
    assert(ended > 3 && made > 5 && lost > 0, `${ended} ends, ${made} results, ${lost} lost`);
});

// So that nothing else has to be right for the tests above
test("other threads really decode the cells", async () => {
    const seen = [0, 0, 0];
    let count = 0;
    const start = ({ message }) => {
        const n = count++, take = works(answer => setImmediate(() => message(answer)), codec("heic"), share => create(all, share));
        return { send: value => setImmediate(() => { if (value.cell) seen[n]++; take(value); }), hold() {}, end() {} };
    };
    await team(start, 3, { grows: true })({ input: photo(), options: { width: 100 } });
    assert.equal(seen[0] + seen[1] + seen[2], 24 * 36);
    assert(Math.min(...seen) > 50, `${seen}`);
    // One that doesn't grow only asks those that are there already.
    count = 0; seen.fill(0);
    await team(start, 3)({ input: photo(), options: { width: 100 } });
    assert.deepEqual([count, ...seen], [1, 0, 0, 0]);
});
