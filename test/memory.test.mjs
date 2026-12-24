// It's proven that the memory of the common module is enough for each picture
// that is accepted, see Memories in native/proofs/Claims.lean. The proof is about
// malloc and about sums of what the code requests. These tests compare both with
// the module.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { createAPI } from "../dist/api.mjs";
import { instantiate } from "../dist/engine/modules.mjs";
import { animated, filtered, flat, growing, movie, png, svg } from "./inputs.mjs";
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

// All of the picture is in one strip. Each decoder of libtiff has its own plan.
const tiff = (plan, decoder) => (n, w, h, outW, outH) => plan(n, w, h, outW, outH, w, h)[decoder];
const readers = {
    png: plans.readPng, interlaced: plans.readRarePng, gray: plans.readPng, noise: plans.readPng,
    jpeg: plans.readJpeg, progressive: plans.readJpeg, grain: plans.readJpeg, rare: plans.readRareJpeg,
    webp: plans.readWebp, single: plans.readWebp, gif: plans.readGif,
    tiff: tiff(plans.readTiffRows, 0), tiffJpeg: tiff(plans.readTiffStrips, 1), tiffWebp: tiff(plans.readTiffRows, 3),
};
const writers = {
    webp: plans.writeWebp, png: plans.writePng,
    jpeg: (w, h, bytes, quality) => plans.writeJpeg(w, h, quality < 90 ? 16 : 8, bytes),
};
const sources = {
    ...flat, noise: (w, h) => png(w, h, true), single: (w, h) => flat.animated(w, h, 1), slides: (w, h) => flat.movie(w, h, 3),
    restored: (w, h) => flat.movie(w, h, 3, 3), growing: (w, h) => growing(w, h, 6),
    frames: (w, h) => flat.animated(w, h, 3), storm: (w, h) => animated(w, h, Array(3).fill(noise)),
    grain: () => grain,
};
const frames = { webp: plans.webpMovie, png: plans.webpPictures };
const slides = { webp: plans.gifMovie, png: plans.gifPictures };
const animations = { slides, restored: slides, growing: slides, frames, storm: frames };

const unlimited = createAPI({ core: async () => (await limited(whole))() });

const noise = Buffer.from((await unlimited.convert(png(800, 800, true), { quality: 100 })).data);
const grain = (await unlimited.convert(png(1000, 1000, true), { format: "jpeg" })).data;
const pixels = async file => (await unlimited.convert(file, { format: "png" })).data;

// Convert with exactly the memory of the plan. The first attempt may need more.
async function check(kind, w, h, options) {
    const { format = "webp", quality = 90 } = options, input = sources[kind](w, h);
    const expected = await unlimited.convert(input, options), { width, height, data } = expected;
    const sizes = [input.length, w, h, width, height];
    // A file that is written in the simple way is larger if there is noise.
    const output = format !== "jpeg" && ["noise", "grain"].includes(kind) ? plans.rawFile(width, height) : data.length;
    const bytes = animations[kind] ? animations[kind][format](...sizes).needs
        : max(readers[kind](...sizes).needs, writers[format](width, height, output, quality).needs);
    assert(bytes <= whole, `${bytes} bytes`);
    const instances = [], create = await limited(bytes);
    const api = createAPI({ core: async () => (instances.push(await create()), instances.at(-1)) });
    const result = await api.convert(input, options);
    assert.deepEqual([result.width, result.height, result.frames], [width, height, expected.frames]);
    // The normal way finds the same. The simple one has other bytes, but the
    // same pixels if none are lost.
    if (!instances.some(v => v._exhausted())) assert(Buffer.from(data).equals(result.data));
    else if (quality === 100 && format === "webp") assert(Buffer.from(await pixels(result.data)).equals(await pixels(data)));
    const used = Math.max(...instances.map(v => v.HEAPU8.length));
    return { bytes, used, instances: instances.length };
}

// These are close to the limits, or have extreme proportions.
for (const [kind, w, h, ...results] of [
    ["png", 8192, 1464, { width: 5700 }, { width: 5700, format: "png" }, { width: 5000, format: "jpeg", quality: 80 }, { width: 1, height: 1 }],
    ["png", 4096, 4096, { width: 1024 }],
    ["interlaced", 2300, 2100, { width: 2299 }, { width: 100, quality: 100 }],
    ["noise", 1440, 1440, { quality: 100 }, { format: "png" }, { format: "jpeg", quality: 100 }, { format: "jpeg", quality: 60 }, {}],
    ["noise", 8192, 200, { width: 8191 }, { height: 1 }],
    ["noise", 200, 8192, { height: 8191, format: "png" }, { width: 1, quality: 100 }],
    ["jpeg", 8192, 6400, { width: 2700 }, { width: 2700, format: "jpeg" }, { width: 360, height: 480 }],
    ["progressive", 6400, 8192, { width: 2100 }, { width: 2100, format: "png" }, { width: 1300, quality: 100 }],
    ["grain", 1000, 1000, {}, { quality: 100 }, { format: "png" }],
    ["rare", 1448, 1448, { width: 1440 }, { format: "jpeg" }],
    ["webp", 3464, 3464, { width: 2400 }, { width: 2400, format: "jpeg" }],
    ["single", 3000, 2000, { width: 2999, format: "png" }],
    ["gif", 8192, 1464, { width: 5700 }],
    ["gif", 1024, 1024, { width: 1023, format: "png" }],
    ["tiff", 1448, 1448, { width: 1447 }],
    ["tiffJpeg", 1448, 1448, { width: 1447 }, { width: 1447, format: "jpeg" }],
    ["tiffWebp", 8192, 256, { width: 8191 }, { width: 128, format: "png" }],
    ["slides", 1448, 1448, {}, { width: 1447, quality: 100 }, { width: 700, format: "png" }],
    ["restored", 1448, 1448, { quality: 100 }, { width: 1447, format: "png" }],
    ["growing", 1448, 1448, {}, { width: 1447, quality: 100 }],
    ["frames", 1448, 1448, {}, { width: 1447 }, { width: 700, format: "png" }],
    ["storm", 800, 800, {}, { width: 799 }, { quality: 100 }],
]) {
    for (const options of results) test(`${kind} with ${w} × ${h} pixels to ${JSON.stringify(options)}`, async t => {
        const { bytes, used, instances } = await check(kind, w, h, options);
        t.diagnostic(`plan ${(bytes / 1e6).toFixed(1)} MB, used ${(used / 1e6).toFixed(1)} MB, ${instances} instances`);
    });
}

// The plans have room for the worst picture. These numbers are what some others
// need, in MB: at all, and without a second attempt. They show a change which
// requests more, even if there is still room for these pictures.
async function works(pages, again, input, options) {
    const instances = [], create = await limited(pages * page);
    const api = createAPI({ core: async () => (instances.push(await create()), instances.at(-1)) });
    return api.convert(input, options).then(() => again || !instances.some(v => v._exhausted()), () => false);
}
async function least(...conversion) {
    let low = 20, high = whole / page;
    while (low < high) {
        const middle = low + high >> 1;
        if (await works(middle, ...conversion)) high = middle;
        else low = middle + 1;
    }
    return (low * page / 1e6).toFixed(2);
}
for (const [kind, w, h, options, ...numbers] of [
    ["png", 3000, 2000, { width: 2000 }, 12.4, 26.2],
    ["gray", 3000, 2000, { width: 1000 }, 4.2, 7.5],
    ["interlaced", 500, 400, { width: 300 }, 2.5, 2.5],
    ["noise", 1200, 1200, {}, 12.9, 17.4],
    ["noise", 1200, 1200, { quality: 100 }, 12.9, 40.7],
    ["noise", 1200, 1200, { width: 1000, quality: 70 }, 11.2, 13.4],
    ["noise", 700, 700, { format: "png" }, 5.6, 5.6],
    ["noise", 700, 700, { format: "jpeg", quality: 100 }, 5.7, 5.7],
    ["jpeg", 3000, 2000, { width: 2000 }, 6.1, 6.1],
    ["jpeg", 3000, 2000, { width: 2000, format: "jpeg" }, 17.5, 17.5],
    ["jpeg", 3000, 2000, { width: 1500, quality: 100 }, 7.5, 15.2],
    ["progressive", 3000, 2000, { width: 2000, format: "png" }, 17.0, 17.0],
    ["progressive", 6000, 4000, { width: 1500 }, 8.0, 8.0],
    ["grain", 1000, 1000, {}, 8.2, 9.4],
    ["grain", 1000, 1000, { quality: 100 }, 11.3, 28.1],
    ["rare", 1200, 1200, { width: 1000 }, 9.9, 9.9],
    ["scans", 1200, 800, { width: 1000 }, 5.9, 5.9],
    ["webp", 2000, 1500, { width: 1500 }, 16.9, 17.0],
    ["single", 2000, 1500, { width: 1500 }, 16.9, 17.0],
    ["gif", 2000, 1500, { width: 1500 }, 11.1, 17.8],
    ["gif", 900, 900, { width: 700 }, 6.5, 6.5],
    ["tiff", 1200, 1000, { width: 1100 }, 6.7, 10.8],
    ["tiffJpeg", 1200, 1000, { width: 1100 }, 20.6, 20.6],
    ["tiffWebp", 1200, 1000, { width: 1100 }, 14.1, 14.1],
    ["slides", 1200, 1000, {}, 12.4, 12.4],
    ["slides", 1200, 1000, { width: 1000, quality: 100 }, 14.3, 17.6],
    ["slides", 1200, 1000, { width: 700, format: "png" }, 16.7, 16.7],
    ["restored", 1200, 1000, { width: 1000 }, 9.7, 9.7],
    ["restored", 1200, 1000, { width: 700, format: "png" }, 21.5, 21.5],
    ["growing", 1200, 1000, {}, 21.4, 32.4],
    ["frames", 1200, 1000, {}, 16.1, 16.1],
    ["frames", 1200, 1000, { width: 1000, quality: 100 }, 20.6, 21.3],
    ["frames", 1200, 1000, { width: 700, format: "png" }, 12.5, 12.5],
    ["storm", 800, 800, { width: 600 }, 20.2, 20.1],
    ["storm", 800, 800, { quality: 100 }, 22.7, 35.7],
    ["storm", 800, 800, { format: "png" }, 15.4, 15.4],
]) test(`${kind} with ${w} × ${h} pixels to ${JSON.stringify(options)} needs ${numbers[0]} MB`, async () => {
    const input = sources[kind](w, h);
    for (const [i, megabytes] of numbers.entries()) {
        const conversion = [i === 0, input, options], pages = Math.ceil(megabytes * 1e6 / page);
        if (await works(pages, ...conversion) && !await works(pages - 4, ...conversion)) continue;
        assert.fail(`It needs ${await least(...conversion)} MB instead of ${megabytes}. Compare the code with its plan in Rules.lean.`);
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

// Most memory is not set to zero before its use. Without this, a picture could
// show parts of another one.
test("a result does not depend on what was in the memory before", async () => {
    const create = await limited(whole);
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
