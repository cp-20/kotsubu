// It's proven that the memory of the common module is enough for each picture
// that is accepted, see Memories in native/proofs/Claims.lean. The proof is about
// malloc and about sums of what the code requests. These tests compare both with
// the module.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { createAPI } from "../dist/api.mjs";
import { instantiate } from "../dist/engine/modules.mjs";
import { animation, CLEAN, convertSvg, DRAW } from "../src/engine/core.mjs";
import { beginFlow } from "../src/engine/flow.mjs";
import { animated, filtered, flat, growing, movie, png, svg } from "./inputs.mjs";
import { addNoise, anySize, exact, large, plansFor, run, source } from "./memory-cases.mjs";
import * as plans from "./memory-plans.mjs";

const { max } = Math, page = 65536, whole = 64 << 20;
const glue = readFileSync(new URL("../dist/wasm/raster.mjs", import.meta.url), "utf8");
const wasm = readFileSync(new URL("../dist/wasm/raster.wasm", import.meta.url));

// The number at a position, and what follows it
function number(at) {
    let value = 0, shift = 0, byte;
    do {
        byte = wasm[at++];
        value += (byte & 127) * 2 ** shift;
        shift += 7;
    } while (byte & 128);
    return [value, at];
}

// Where the module says how many pages its memory has at first (in one byte), and can have
const [initial, first, last] = (() => {
    for (let at = 8; at < wasm.length;) {
        const kind = wasm[at], [size, start] = number(at + 1);
        if (kind === 5) {
            const [, limit] = number(start + 2), [most, end] = number(limit);
            assert.deepEqual([wasm[start], wasm[start + 1], limit, most], [1, 1, start + 3, whole / page]);
            return [start + 2, limit, end];
        }
        at = start + size;
    }
})();

// The common module, but with less memory
const smaller = new Map();
async function limited(bytes) {
    const pages = Math.ceil(bytes / page);
    if (!smaller.has(pages)) {
        const binary = Buffer.from(wasm);
        binary[initial] = Math.min(binary[initial], pages);
        for (let at = first, rest = pages; at < last; at++, rest >>= 7) binary[at] = rest & 127 | (at < last - 1 ? 128 : 0);
        assert(glue.includes(String(whole)));
        const text = glue.replaceAll(String(whole), String(pages * page));
        const { default: create } = await import("data:text/javascript," + encodeURIComponent(text));
        smaller.set(pages, [create, new WebAssembly.Module(binary)]);
    }
    return () => instantiate(...smaller.get(pages));
}

test("the documentation has the limits of the plans", () => {
    const text = readFileSync(new URL("../docs/api.md", import.meta.url), "utf8").replace(/\[([^\]]*)\]\([^)]*\)/g, "$1");
    const row = (kind, ...numbers) => `| ${[kind, ...numbers.map(n => n.toLocaleString("en-US"))].join(" | ")} |`;
    for (const [kind, { always, accepted }] of Object.entries(plans.limits)) assert(text.includes(row(kind, always, accepted)), kind);
});

test("the heap starts where the plans assume", async () => {
    const v = await (await limited(whole))(), start = v._heap_end() - 48;
    assert(start <= plans.firstAddress && start % 16 === 0, `The heap starts at ${start}.`);
    // Nothing is in there yet.
    assert.equal(v._malloc(1), start + 24);
});

// native/proofs/Trial.lean has the same calls for its model of the allocator.
test("malloc, memalign, realloc and free do what the proofs assume", async () => {
    const { filler, room, sums } = plans.trial, limit = 4 << 20, create = await limited(limit);
    // The first block is so large that the others have the same room as in the model. All
    // addresses count from there.
    const at = (await create())._malloc(1), size = limit - room - 4 - at, base = limit - room, v = await create();
    assert(size > filler);
    assert.equal(v._malloc(size), at);
    let seed = 1, sum = 0, refused = 0;
    const below = n => Math.floor((seed = Math.imul(1664525, seed) + 1013904223 >>> 0) * n / 2 ** 32);
    const bytes = (near = 2 ** below(21)) => below(4) ? below(near) : max(0, near + below(25) - 12);
    const blocks = [];
    for (const [i, expected] of sums.entries()) {
        for (let j = 0; j < 100; j++) {
            const kind = below(10);
            let answer = 0;
            if (blocks.length === 80 || blocks.length && kind < 4) {
                const [last, at] = [blocks.length - 1, below(blocks.length)];
                v._free(blocks[at]);
                blocks[at] = blocks[last];
                blocks.pop();
            } else if (blocks.length && kind === 4) {
                const at = below(blocks.length);
                answer = v._realloc(blocks[at], bytes() + 1);
                refused += !answer;
                if (answer) blocks[at] = answer;
            } else {
                answer = kind === 5 ? v._memalign(16, bytes()) : v._malloc(bytes());
                refused += !answer;
                if (answer) blocks.push(answer);
            }
            sum = (31 * sum + (answer ? answer - base : 1)) % 2 ** 32;
        }
        assert.equal(sum, expected, `One of the calls from number ${100 * i} on has another answer.`);
    }
    assert(refused > 300, `${refused} refused`);
});

/* ---- Conversions ---- */

const create = await limited(whole);
const unlimited = createAPI({ core: create });
await addNoise(create);

const name = (kind, w, h, options) => `${kind} with ${w} × ${h} pixels to ${JSON.stringify(options)}`;
const pixels = async file => Buffer.from((await unlimited.convert(file, { format: "png" })).data);

// The careful attempt works with exactly the memory of the plan. The first one may need more.
for (const [kind, w, h, ...results] of large) for (const options of results) test(name(kind, w, h, options), async t => {
    const file = source(kind, w, h), careful = { ...options, careful: 1 };
    const v = await create(), found = run(v, kind, file, w, h, careful);
    assert(!found.status, `status ${found.status}`);
    if (/profile/i.test(kind)) assert(["ICCP", "iCCP", "ICC_PROFILE"].some(name => Buffer.from(found.data).includes(name)), "no profile");
    const stages = plansFor(kind, file.length, w, h, options, found), needs = max(...stages.map(plan => plan.needs));
    t.diagnostic(`plan ${(needs / 1e6).toFixed(1)} MB, used ${(v._heap_end() / 1e6).toFixed(1)} MB`);
    assert(needs <= whole, `The plan needs ${needs} bytes.`);
    // Animations have optional blocks, which are not in the plan.
    if (stages.length > 1) assert(v._heap_end() <= needs, `It needs ${v._heap_end()} bytes instead of ${needs}.`);
    const smaller = await limited(needs), same = run(await smaller(), kind, file, w, h, careful);
    assert(!same.status, `status ${same.status}`);
    assert.deepEqual([same.width, same.height, same.frames], [found.width, found.height, found.frames]);
    if (kind.startsWith("pixel") || options.format === "avif") return;
    // Both attempts together, and what the first one finds if it has enough memory
    const instances = [], api = createAPI({ core: async () => (instances.push(await smaller()), instances.at(-1)) });
    const [result, best] = [await api.convert(file, options), await unlimited.convert(file, options)];
    // The simple way has other bytes, but the same pixels if none are lost.
    if (!instances.some(v => v._exhausted())) assert(Buffer.from(best.data).equals(result.data));
    else if (options.quality === 100 && !options.format) assert((await pixels(result.data)).equals(await pixels(best.data)));
});

// The plans have room for the worst picture. These numbers show a change which requests
// much more, even if there is still room for these pictures. What the module has from the
// start doesn't count.
for (const [kind, w, h, options, ...megabytes] of exact) test(`${name(kind, w, h, options)} needs ${megabytes[0]} MB`, async () => {
    const file = source(kind, w, h), peaks = [];
    for (const careful of [1, 0]) {
        const v = await create(), start = v._heap_end(), { status } = run(v, kind, file, w, h, { ...options, careful });
        assert(!status, `status ${status}`);
        peaks.push((v._heap_end() - start) / 1e6);
    }
    assert(peaks.every((peak, i) => Math.abs(peak - megabytes[i]) < 0.15),
        `It needs ${peaks.map(peak => peak.toFixed(2))} MB instead of ${megabytes}. Compare the code with its plan in Rules.lean.`);
});

/* ---- The size of an animation ---- */

// The bytes of each frame, with its header
function frameSizes(file, webp) {
    const view = new DataView(file.buffer, file.byteOffset, file.length), sizes = [];
    for (let at = webp ? 12 : 8, size; at < file.length; at += size) {
        size = view.getUint32(at + 4 * webp, webp);
        size += webp ? 8 + size % 2 : 12;
        const name = String.fromCharCode(...file.subarray(at + 4 * !webp, at + 4 * !webp + 4));
        if (name === "ANMF" || name === "fcTL") sizes.push(size);
        if (name === "IDAT" || name === "fdAT") sizes[sizes.length - 1] += size;
    }
    return sizes;
}

// See Movies in native/proofs/Claims.lean. Lossy frames of the first attempt can be larger.
test("no frame is larger than the proofs say", async () => {
    const v = await create();
    let seed = 1;
    const some = n => Math.floor((seed = Math.imul(1664525, seed) + 1013904223 >>> 0) * n / 2 ** 32);
    const color = { smooth: () => some(256), hard: () => 255 * some(2) };
    for (const [w, h] of [[1, 1], [2, 2], [3, 3], [5, 5], [8, 8], [16, 16], [17, 17], [17, 170], [100, 100], [200, 150], [1, 2968], [2968, 1]])
        for (const kind of ["smooth", "hard"]) for (const alpha of [false, true]) {
            const frames = Array.from({ length: w * h < 300 ? 40 : 3 }, () => Uint8Array.from({ length: 4 * w * h },
                (_, i) => i % 4 < 3 ? color[kind]() : alpha ? 1 + some(255) : 255));
            for (const [format, quality, careful] of [["webp", 99, 1], ["webp", 100, 1], ["webp", 100, 0], ["png", 100, 1], ["png", 100, 0]]) {
                let next = 0;
                const reader = { width: w, height: h, frames: frames.length, loops: 0, next: () => ({ data: frames[next++].slice(), ms: 50 }) };
                const webp = format === "webp", options = { format, quality, careful, width: 0, height: 0 };
                const { status, data } = animation(v, reader, options);
                assert(!status, `status ${status}`);
                const sizes = frameSizes(data, webp), most = webp ? 4 * w * h + 128 : Math.floor((4 * w + 1) * h * 1.01) + 256;
                assert.equal(sizes.length, frames.length);
                assert(max(...sizes) <= most, `${max(...sizes)} bytes for ${w} × ${h} pixels, ${JSON.stringify(options)}`);
            }
        }
});

// Growing takes time.
test("the memory doesn't have to grow for small pictures", async () => {
    for (const kind of ["png", "noise", "jpeg", "progressive", "grain", "webp", "lossy", "gif"]) for (const width of [320, 160]) {
        const v = await create(), size = v.HEAPU8.length;
        run(v, kind, source(kind, 320, 240), 320, 240, { width });
        assert.equal(v.HEAPU8.length, size, `${kind} to ${width} pixels needs ${v._heap_end()} bytes`);
    }
});

// A library that doesn't check whether it got its memory writes to address 0,
// and WebAssembly doesn't stop that. Without this, a picture could be damaged.
test("a conversion fails if there is not enough memory, at any moment", async () => {
    const create = await limited(whole), fewest = Math.ceil((await create())._malloc(1) / page);
    for (const [kind, w, h, options] of [["noise", 400, 400, {}], ["png", 700, 500, { width: 600 }], ["interlaced", 400, 300, { width: 200 }],
        ["jpeg", 700, 500, { width: 600 }], ["rare", 400, 400, {}], ["webp", 700, 500, { width: 600 }], ["gif", 700, 500, {}], ["tiffJpeg", 300, 300, {}]]) {
        const input = kind === "noise" ? png(w, h, true) : flat[kind](w, h), lossless = { ...options, quality: 100 };
        const right = await pixels((await unlimited.convert(input, lossless)).data);
        let refused = 0;
        for (let pages = fewest, enough = 0; enough < 3; pages++) {
            const api = createAPI({ core: await limited(pages * page) }), text = `${kind} with ${pages} pages`;
            const result = await api.convert(input, lossless).catch(error => error);
            if (result.data) assert(Buffer.from(await pixels(result.data)).equals(right), text);
            else assert.deepEqual([result.code, result.cause], ["LIMIT_EXCEEDED", undefined], text);
            enough = result.data ? enough + 1 : 0;
            refused += !result.data;
        }
        assert(refused, kind);
    }
});

// A function that checks whether all memory of a new instance is free again. Then it is a single
// block, and this one fits without more memory. Its start can have moved by 8 bytes, for a block
// at a multiple of 16.
function nothingLeft(v) {
    const start = v._heap_end() - 48;
    return (...about) => {
        const end = v._heap_end(), block = v._malloc(end - start - 72 - 8);
        v._free(block);
        assert(block && v._heap_end() === end, `Something is left after ${JSON.stringify(about)}.`);
    };
}

// An instance converts many pictures. What one of them leaves is missing for all others.
test("a conversion leaves nothing in the memory", async () => {
    const v = await create(), check = nothingLeft(v), [w, h] = [61, 43];
    // A stream has the instance for itself.
    const pool = { take: async () => ({ core: v }), resume: (taken, work) => work(v), release() {} };
    const inside = (type, file) => Buffer.from(`<svg xmlns="http://www.w3.org/2000/svg" width="${w}" height="${h}">
        <image width="${w}" height="${h}" href="data:image/${type};base64,${Buffer.from(file).toString("base64")}"/></svg>`);
    for (const kind of anySize) {
        const file = source(kind, w, h), { length } = file;
        // Each one also ends too early, or is damaged close to its end.
        const damaged = Buffer.from(file).fill(0x5a, max(0, length - 40), max(0, length - 20));
        for (const [state, data] of Object.entries({ right: file, half: file.subarray(0, length >> 1), damaged })) {
            for (const [format, quality] of [["webp", 80], ["webp", 100], ["png", 90], ["jpeg", 80], ["jpeg", 95], ["avif", 60]])
                for (const width of [0, 20]) {
                    run(v, kind, data, w, h, { format, quality, width });
                    check(kind, state, format, quality, width);
                }
            const type = { 0x89: "png", 0xff: "jpeg", 0x47: "gif", 0x52: "webp" }[file[0]];
            if (!type) continue;
            convertSvg(v, inside(type, data), { width: 0, height: 0, format: "webp", quality: 80 }, DRAW | CLEAN);
            check(kind, state, "inside of an SVG file");
            for (const end of ["finish", "close"]) {
                const p = { format: "webp", quality: 80, width: 20, height: 20 }, flow = await beginFlow(pool, type, p);
                for (let at = 0; at < data.length; at += 1000) flow?.push(data.subarray(at, at + 1000));
                if (end === "finish") flow?.finish(data);
                flow?.close();
                check(kind, state, "as a stream", end);
            }
        }
    }
});

// The proofs of codec.c allow all calls in any order until a handle is given back. Here they
// come at random: too early, too late, twice, for no bytes, or with numbers that make no sense.
test("calls in any order do no harm", async () => {
    const v = await create(), check = nothingLeft(v), [w, h] = [61, 43], size = 4 * w * h;
    let seed = 7, results = 0;
    const some = n => (seed = seed * 48271 % 2147483647) % n, one = (...all) => all[some(all.length)];
    const odd = () => one(-1, 0, 1, 7, 8193, 2 ** 31 - 1, -(2 ** 31));
    // Any status is fine, but a result has to be complete.
    function look(result) {
        const [status, width, height, , , , , first, , bytes] = v.HEAPU32.subarray(result / 4, result / 4 + 10);
        if (!status) assert(width >= 1 && width <= 8192 && height >= 1 && height <= 8192 && first && bytes);
        results += !status;
        for (let times = one(1, 1, 2); times; times--) v._free_output();
        return status;
    }
    // Somebody else gets the memory of a result as soon as it is free. Then nobody may write there.
    const others = [];
    function reuse() {
        for (const n of [100, 3000, 70000]) {
            const block = v._malloc(n);
            v.HEAPU8.fill(0xa5, block, block + n);
            others.push([block, n]);
        }
    }
    function giveBack() {
        for (const [block, n] of others.splice(0)) {
            assert(v.HEAPU8.subarray(block, block + n).every(x => x === 0xa5), "Something was written to the memory of others.");
            v._free(block);
        }
    }
    const at = v._malloc(size), files = anySize.map(kind => source(kind, w, h));
    const streams = files.filter(file => [0x89, 0xff, 0x47].includes(file[0]));
    for (let round = 0; round < 1500; round++) {
        const file = one(...streams), flow = v._flow_new(one(0, 20, w), one(0, 20, h), one(1, 80, 100));
        for (let fed = 0, calls = some(20); calls; calls--) {
            const n = one(0, 1, 12, 13, 500, 5000, file.length), left = Math.min(n, file.length - fed);
            const place = some(8) ? v._flow_reserve(flow, left) : 0;
            if (place) v.HEAPU8.set(file.subarray(fed, fed + left), place);
            // Without a place, there may be room from an earlier call. Nobody wrote anything there.
            if (v._flow_push(flow, some(8) ? left : odd()) >= 0 && place) fed += left;
            if (!some(6)) look(v._flow_finish(flow));
        }
        v._flow_drop(flow);
    }
    for (let round = 0; round < 500; round++) {
        const frames = 1 + some(4), sequence = v._sequence_new(w, h, frames, some(3), one(0, 20), 0, one(80, 100), some(2), 1 + some(8), some(2));
        for (let calls = some(9), complete = false; calls; calls--) {
            if (some(3)) v._sequence_push(sequence, at, some(5) ? size : some(size), some(5) ? 40 : odd());
            else {
                const status = look(v._sequence_output(sequence));
                assert(!complete || status === 422, "There is a second result.");
                complete ||= !status;
                reuse();
            }
        }
        v._sequence_free(sequence);
        giveBack();
    }
    for (let round = 0; round < 500; round++) {
        const file = one(...files), block = v._malloc(32 + file.length), gif = file[0] === 0x47;
        const [open, next, close] = gif ? [v._gif_open, v._gif_next, v._gif_close] : [v._movie_open, v._movie_next, v._movie_close];
        v.HEAPU8.set(file, block + 32);
        const movie = open(block + 32, file.length, one(0, 20), 0, block);
        for (let calls = movie && some(9), i = 0; calls; calls--) i += !!next(movie, some(5) ? i : odd(), block + 16);
        if (movie) close(movie);
        v._free(block);
    }
    for (let round = 0; round < 3000; round++) {
        const file = one(...files), raw = some(2), length = raw ? some(8) ? size : 1 + some(size) : file.length, data = v._malloc(length);
        v.HEAPU8.set(raw ? v.HEAPU8.subarray(at, at + length) : file, data);
        const usual = (...values) => some(12) ? one(...values) : odd(), sides = [usual(0, 20, 300), usual(0, 20, 300)], quality = usual(1, 80, 95, 100);
        look(some(8) ? v._proxy_convert(data, length, ...sides, quality, usual(0, 1, 2, 3, 4), raw ? usual(w) : 0, raw ? usual(h) : 0, one(0, 0, 500),
            usual(1, 2, 3, 4, 5, 6, 7, 8), usual(0, 1, 2), some(2)) : v._svg_convert(data, length, ...sides, quality, usual(0, 1, 2, 3, 4), usual(1, 2, 3)));
    }
    v._free(at);
    check("random calls");
    assert(results > 1000, `Only ${results} calls had a result.`);
});

// Most memory is not set to zero before its use. Without this, a picture could
// show parts of another one.
test("a result does not depend on what was in the memory before", async () => {
    const used = createAPI({ async core() {
        const v = await create(), size = 12 << 20, at = v._malloc(size);
        v.HEAPU8.fill(0xa7, at, at + size);
        v._free(at);
        return v;
    } });
    // What the same conversion leaves is where the next one looks for the same.
    const again = createAPI({ core: create });
    const twice = { convert: (...x) => again.convert(...x).catch(() => {}).then(() => again.convert(...x)) };
    const small = movie(), corner = [Buffer.from(small), flat.movie(60, 40, 2), animated(60, 40, [flat.webp(60, 40)].concat(flat.webp(60, 40)), 50, [77, 90])];
    corner[0].set([9, 0, 7], 6);
    corner[1].set([77, 0, 90], 6);
    const files = [png(), png(200, 150, true), small, ...corner, growing(60, 40, 3), growing(200, 130, 3), svg,
        ...[1, 2, 3, 4].flatMap(samples => [2, 3, 4].map(filter => filtered(90, 70, samples, filter))),
        ...Object.keys(flat).map(name => flat[name](61, 43, 2)), ...["png", "jpeg", "gif", "webp"].map(name => flat[name](700, 600))];
    for (const file of files) for (const [format, quality] of [["webp", 80], ["webp", 100], ["png", 90], ["jpeg", 80], ["baseline-jpeg", 95]])
        for (const width of [33, 128]) {
            const options = { format, quality, width, height: width };
            const [a, ...others] = await Promise.all([unlimited, used, twice].map(api => api.convert(file, options).then(x => x.data, e => Buffer.from(e.code))));
            for (const b of others) assert(Buffer.from(a).equals(b), `${JSON.stringify(options)} for ${Buffer.from(file.subarray(0, 40)).toString("hex")}`);
        }
});
