// Compare the requests for memory with the plans in proofs/Rules.lean. The proofs say that
// a request succeeds if the plan has room for it. This looks at each request of random
// conversions that take the ways with the least memory, in the version of the common
// module that reports them. See compact.sh, and careful.h for optional blocks.
//
//   node memory.mjs RASTER_MJS [ROUNDS [SEED [KIND...]]]
//   node memory.mjs RASTER_MJS large [PART/PARTS]           the cases of test/memory.test.mjs close to the limits
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { addNoise, large, plansFor, run, source } from "../../test/memory-cases.mjs";

const [file, rounds = 300, first = 1, ...wanted] = process.argv.slice(2);
const { default: create } = await import(pathToFileURL(file));
const wasm = new WebAssembly.Module(readFileSync(file.replace(/mjs$/, "wasm")));
// In their order: a block and its size, a block that is free again, or whether the
// following blocks are optional
let events = [];
const v = await create({
    instantiateWasm(imports, receive) {
        const instance = new WebAssembly.Instance(wasm, imports);
        receive(instance, wasm);
        return instance.exports;
    },
    onRequest: (block, size) => events.push({ block, size }),
    onFree: block => events.push({ block }),
    onOptional: now => events.push({ optional: !!now }),
    print: line => console.log(line),
    printErr: line => console.log(line),
});

// The sizes of blocks, and how often each one comes in a row
function list(blocks) {
    const found = [];
    for (const { size } of blocks) found.at(-1)?.[0] === size ? found.at(-1)[1]++ : found.push([size, 1]);
    return found.map(([size, n]) => n > 1 ? `${n} × ${size}` : size).join(", ") || "none";
}

// The first event that a stage has no room for, or the number of events, and the largest
// share of the plan that was needed before. This counts like Moment.next in
// proofs/Claims.lean: a block counts until it is free and all newer ones are free too.
function check(from, { most, largest }) {
    const counted = [], used = new Map();
    let sum = 0, optional = 0, share = 0;
    for (let i = from; i < events.length; i++) {
        const { block, size, optional: now } = events[i];
        if (now !== undefined) {
            assert(now || !counted.slice(optional).some(b => !b.free), "An optional block is still in use.");
            optional = now ? counted.length : 0;
        } else if (size === undefined) {
            if (used.has(block)) used.get(block).free = true;
            used.delete(block);
            while (counted.length && counted.at(-1).free) sum -= counted.pop().size + 40;
        } else {
            sum += size + 40;
            if (!optional) {
                if (sum > most || size > largest)
                    return [i, share, `${size} bytes when these count: ${list(counted)}. The plan has ${most}, and up to ${largest} for a block.`];
                share = Math.max(share, sum / most);
            }
            const b = { size };
            counted.push(b);
            used.set(block, b);
        }
    }
    return [events.length, share];
}

// The moments when no more blocks are in use than a stage can start with
function starts({ leftNumber, leftBytes }) {
    const used = new Map(), found = [];
    let bytes = 0;
    events.forEach(({ block, size }, i) => {
        if (size !== undefined) used.set(block, size), bytes += size;
        else if (used.has(block)) bytes -= used.get(block), used.delete(block);
        if (used.size <= leftNumber && bytes <= leftBytes) found.push(i + 1);
    });
    assert.equal(used.size, 0, `${used.size} blocks with ${bytes} bytes are still in use.`);
    return found;
}

// Reading ends and writing starts at one of these moments.
function compare(stages) {
    const [end, share, problem] = check(0, stages[0]);
    const moments = starts(stages.at(-1));
    if (stages.length === 1) return assert(!problem, problem), share;
    let last = problem;
    for (const moment of moments.filter(i => i <= end).reverse().slice(0, 200)) {
        const [, other, wrong] = check(moment, stages[1]);
        if (!wrong) return Math.max(share, other);
        last = `${problem ?? "reading is fine"}, then ${wrong}`;
    }
    assert.fail(last);
}

/* ---- Conversions ---- */

const [stills, movies] = await addNoise(() => v, []);
// Each frame needs a new row and column, and colors with half the resolution need two pixels.
const least = { growing: [15, 6], tiffOld: [2, 2] };

function randomCases(rounds, seed) {
    const random = n => Math.floor((seed = Math.imul(1664525, seed) + 1013904223 >>> 0) * n / 2 ** 32);
    const kinds = wanted.length ? wanted : [...stills, ...movies];
    return Array.from({ length: rounds }, (_, i) => {
        const kind = kinds[i % kinds.length], most = movies.includes(kind) ? 1 << 19 : 1 << 20, [leastW, leastH] = least[kind] ?? [1, 1];
        // Sides of all magnitudes. Others are for the proportions. libtiff only reads a tile of
        // this kind if it ends where the picture does.
        const step = kind === "fullPixar" ? 16 : 1;
        let w, h;
        do [w, h] = [0, 0].map(() => step * Math.ceil((1 + random(2 ** (1 + random(13)))) / step));
        while (w * h > most || w * h < 16 || w < leastW || h < leastH);
        const formats = movies.includes(kind) ? ["webp", "png", ...kind === "pixelMovie" ? [] : ["avif"]] : ["webp", "webp", "png", "jpeg", "baseline-jpeg", "rgba"];
        const format = formats[random(formats.length)];
        return [kind, w, h, { format, quality: [60, 90, 100][random(3)], width: random(3) && 1 + random(w), height: random(3) ? 0 : 1 + random(h) }];
    });
}

// The first and every fourth one of them for 1/4
function largest(part) {
    const [k, n] = part === 1 ? [1, 1] : part.split("/").map(Number);
    return large.flatMap(([kind, w, h, ...results]) => results.map(options => [kind, w, h, options])).filter((_, i) => i % n === k - 1);
}

const cases = rounds === "large" ? largest(first) : randomCases(+rounds, +first);
await addNoise(() => v, cases);
const shares = {};
for (const [kind, w, h, options] of cases) {
    const name = `${kind}, ${w} × ${h}, ${JSON.stringify(options)}`, input = source(kind, w, h);
    events = [];
    const result = run(v, kind, input, w, h, { ...options, careful: 1 });
    try {
        assert(!result.status, `status ${result.status}`);
        const share = compare(plansFor(kind, input.length, w, h, options, result));
        shares[kind] = Math.max(shares[kind] ?? 0, share);
    } catch (error) {
        console.error(`${name}: ${error.message}`);
        process.exitCode = 1;
    }
}
console.log(`memory: ${cases.length} conversions, the largest share of a plan: ${Object.entries(shares).map(([kind, x]) => `${kind} ${Math.round(100 * x)} %`).join(", ")}`);
