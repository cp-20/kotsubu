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
import { readInput } from "../dist/engine/input.mjs";
import { opening, stepsOf } from "../dist/engine/steps.mjs";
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

// Large JPEG files go to a thread while they come.
const raw = sharp(Buffer.alloc(3 * 1400 * 1000, Buffer.alloc(99_991).map((_, i) => i * i % 241)), { raw: { width: 1400, height: 1000, channels: 3 } }), [jpeg, progressive] = (await Promise.all([{}, { progressive: true }].map(more => raw.clone().jpeg({ quality: 97, ...more }).toBuffer()))).map(file => new Uint8Array(file));
/** All of these parts belong to one buffer, which has to stay as it is. */
const inParts = (file, size, more = {}) => { let at = 0; return new ReadableStream({ async pull(c) { await more.before?.(at); if (at >= file.length) return c.close(); c.enqueue(file.subarray(at, at += size)); }, cancel() { more.cancelled?.(); } }, { highWaterMark: 0 }); };
const opens = opening(stepsOf(all));

test("large photos that are still coming", async () => {
    assert(jpeg.length > 1 << 20 && progressive.length > 1 << 20);
    const damaged = jpeg.slice().fill(0xff, 700_000, 700_100), before = jpeg.slice();
    await Promise.all([jpeg, progressive, damaged, jpeg.subarray(0, 1_100_000)].flatMap(file => [[3000, { width: 300 }], [65_536, { width: 200, format: "avif" }], [1 << 20, { quality: 50 }]].map(async ([size, options]) =>
        assert.deepEqual(await outcome(threaded, "convert", inParts(file, size), options), await outcome(plain, "convert", file, options)))));
    assert(Buffer.from(before).equals(jpeg));
    const broken = new Error("broken");
    await assert.rejects(threaded.convert(inParts(jpeg, 65_536, { before(at) { if (at > 800_000) throw broken; } })), broken);
    await assert.rejects(threaded.convert(inParts(jpeg, 65_536), { width: 5, more: () => {} }), { code: "INVALID_OPTIONS" });
});

test("a thread that waits for a source also works for others, and keeps the source for a second file", async t => {
    // As a server does: the second file alone doesn't keep a process alive.
    const alive = setInterval(() => {}, 1000);
    t.after(() => clearInterval(alive));
    const heavy = threaded.threads(1), options = { width: 200, format: "avif" };
    let go, asked = 0;
    const waits = new Promise(done => { go = done; }), body = inParts(jpeg, 65_536, { before: at => { asked++; return at > 600_000 && waits; } });
    const slow = heavy({ key: "slow", body, size: jpeg.length, options, improve: true });
    const other = await heavy({ key: "other", body: new Uint8Array(noise), size: noise.length, options: { width: 50 } });
    assert.equal((await plain.metadata(other.data)).width, 50);
    assert(asked > 5 && asked < 12, `${asked}`);
    go();
    const first = await slow, right = effort => plain.convert(jpeg, { ...options, effort });
    assert(Buffer.from(first.data).equals((await right("balanced")).data));
    const better = await first.improve();
    if (better) assert(Buffer.from(better.data).equals((await right("small")).data));
});

test("nobody reads the whole source for a busy thread, and it's free again after one that ends early", async () => {
    let given = 0, cancelled = 0, piece = 0;
    // A thread that takes two pieces and no more, and then has a result
    const start = ({ message }) => ({ hold() {}, end() {}, send: ({ source, head }) => { if (head || ++piece < 3) setImmediate(() => message({ source })); else if (piece === 8) setTimeout(() => message({ source, result: "done" }), 20); } });
    const run = team(start, 1), source = await readInput(inParts(jpeg, 1000, { before: at => { given = at; }, cancelled: () => cancelled++ }), { size: jpeg.length, opens });
    assert.equal(await run.arriving({}, source), "done");
    await new Promise(setImmediate);
    assert(given < 20_000 && cancelled === 1, `${given} ${cancelled}`);
});

// Threads that are functions of this process. Some of them end at any time, and then nobody hears from them again.
test("threads that end", async () => {
    const input = photo(), options = { width: 120 }, right = (await plain.convert(input, options)).data, large = (await plain.convert(jpeg, options)).data;
    let state = 7, ended = 0, made = 0, lost = 0;
    const random = n => (state = state * 48271 % 2147483647) % n;
    const start = ({ message, gone }) => {
        let here = true, left = random(2) ? Infinity : random(500);
        const answer = (...all) => setImmediate(() => { if (here) message(structuredClone(all[0])); }), take = works(answer, codec("heic"), share => create(all, share), opens);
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
        const jobs = Array.from({ length: 1 + random(4) }, (_, i) => i % 2 === 1);
        for (const [i, one] of (await Promise.allSettled(jobs.map(async comes => comes ? run.arriving({ options }, await readInput(inParts(jpeg, 20_000), { size: jpeg.length, opens })) : run({ input, options })))).entries()) {
            if (one.status === "fulfilled") { assert.deepEqual(one.value.data, jobs[i] ? large : right); made++; }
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
