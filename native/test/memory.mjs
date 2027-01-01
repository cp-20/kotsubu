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
// In their order: a block, its size and the name of its entry in the plan (see planned.h), a block that is free again, whether the
// following blocks are optional, or that a still picture is complete and will be written
let events = [], entry, aligned;
const v = await create({
    instantiateWasm(imports, receive) {
        const instance = new WebAssembly.Instance(wasm, imports);
        receive(instance, wasm);
        return instance.exports;
    },
    onName: text => [, aligned, entry] = text.match(/^(aligned )?PLAN_(\w+)/),
    onRequest(block, size) {
        // PLAN_ALIGNED in planned.h
        events.push({ block, size, entry, more: aligned ? 8 : 0 });
        aligned = entry = undefined;
    },
    onFree: block => events.push({ block }),
    onOptional: now => events.push({ optional: !!now }),
    onWriting: () => events.push({ writing: true }),
    print: line => console.log(line),
    printErr: line => console.log(line),
});

// The sizes of blocks, and how often each one comes in a row
function list(blocks) {
    const found = [];
    for (const { size } of blocks) found.at(-1)?.[0] === size ? found.at(-1)[1]++ : found.push([size, 1]);
    return found.map(([size, n]) => n > 1 ? `${n} × ${size}` : size).join(", ") || "none";
}

// The largest share of its plan that a stage needs. This counts like Moment.next in
// proofs/Claims.lean: a block counts until it is free and all newer ones are free too.
function check(stage, events, { most, largest }) {
    const counted = [], used = new Map();
    let sum = 0, optional = 0, share = 0;
    for (const { block, size, more, optional: now } of events) {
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
                assert(sum + more <= most && size + more <= largest,
                    `${stage}: ${size} bytes when these count: ${list(counted)}. The plan has ${most}, and up to ${largest} for a block.`);
                share = Math.max(share, sum / most);
            }
            const b = { size };
            counted.push(b);
            used.set(block, b);
        }
    }
    return share;
}

// Compare the blocks of each entry: not more of them, no larger ones, and not more bytes together than the plan has for this name.
// Entries that share a name count together, because nobody knows which one a block belongs to.
function checkEntries(stage, events, { entries }) {
    const groups = [], used = new Map();
    for (const [names, number, size] of entries) {
        const all = new Set(names.split(" ")), old = groups.filter(g => [...all].some(name => g.names.has(name)));
        for (const g of old) groups.splice(groups.indexOf(g), 1), g.names.forEach(name => all.add(name));
        const sum = f => old.reduce((sum, g) => sum + g[f], 0);
        groups.push({ names: all, number: sum("number") + number, bytes: sum("bytes") + number * size, largest: Math.max(size, ...old.map(g => g.largest)), blocks: [] });
    }
    for (const { block, size, entry, more, optional } of events) {
        if (optional !== undefined) continue;
        if (size === undefined) {
            const g = used.get(block);
            if (g) g.blocks.splice(g.blocks.findIndex(b => b.block === block), 1), used.delete(block);
        } else if (entry) {
            const g = groups.find(({ names }) => names.has(entry));
            assert(g, `${stage}: The plan has no ${entry}, for ${size} bytes.`);
            g.blocks.push({ block, size });
            used.set(block, g);
            const bytes = g.blocks.reduce((sum, b) => sum + b.size, 0);
            assert(size + more <= g.largest && g.blocks.length <= g.number && bytes <= g.bytes, `${stage}: ${entry} has ${list(g.blocks)}. The plan has ${g.number} of up to ${g.largest} bytes, and ${g.bytes} together.`);
            named.add(entry);
        }
    }
}

// The blocks that are in use after these events
function left(events) {
    const used = new Map();
    for (const { block, size } of events) size === undefined ? used.delete(block) : used.set(block, size);
    return [used.size, [...used.values()].reduce((sum, size) => sum + size, 0)];
}

// An animation has a single plan, also if each of its pictures is written for another module. A still picture has a plan for each stage,
// and the code says when the second one starts: writing_starts() in careful.h. So no request can hide behind the larger plan of the other stage.
function compare(stages) {
    const all = events.filter(({ writing }) => !writing), marks = events.flatMap(({ writing }, i) => writing ? [i] : []);
    assert.deepEqual(left(all), [0, 0], "Some blocks are still in use.");
    if (stages.length === 1) return checkEntries("reading and writing", all, stages[0]), check("reading and writing", all, stages[0]);
    assert.equal(marks.length, 1, "It isn't clear where writing starts.");
    const [reading, writing] = [events.slice(0, marks[0]), events.slice(marks[0] + 1)], [{ leftNumber, leftBytes }, found] = [stages[1], left(reading)];
    assert(found[0] <= leftNumber && found[1] <= leftBytes, `Writing starts with ${found[1]} bytes in ${found[0]} blocks. The plan has ${leftBytes} in ${leftNumber}.`);
    checkEntries("reading", reading, stages[0]);
    checkEntries("writing", writing, stages[1]);
    return Math.max(check("reading", reading, stages[0]), check("writing", writing, stages[1]));
}

/* ---- Conversions ---- */

const [stills, movies] = await addNoise(() => v, []);
// Each frame needs a new row and column, and colors with half the resolution need two pixels.
const least = { growing: [15, 6], tiffOld: [2, 2], tiffOldTile: [2, 2] };

function randomCases(rounds, seed) {
    const random = n => Math.floor((seed = Math.imul(1664525, seed) + 1013904223 >>> 0) * n / 2 ** 32);
    const kinds = wanted.length ? wanted : [...stills, ...movies];
    return Array.from({ length: rounds }, (_, i) => {
        const kind = kinds[i % kinds.length], most = movies.includes(kind) ? 1 << 19 : 1 << 20, [leastW, leastH] = least[kind] ?? [1, 1];
        // Sides of all magnitudes. Others are for the proportions.
        let w, h;
        do [w, h] = [0, 0].map(() => 1 + random(2 ** (1 + random(13))));
        while (w * h > most || w * h < 16 || w < leastW || h < leastH);
        const formats = movies.includes(kind) ? ["webp", "png", ...kind === "pixelMovie" ? [] : ["avif"]] : ["webp", "webp", "png", "jpeg", "baseline-jpeg", "rgba", "avif", "auto", "simple"];
        const format = formats[random(formats.length)];
        // One of the three efforts, and one of the three values for colors, see native/options.h
        return [kind, w, h, { ways: random(3) << 4 | random(3) << 6, format, quality: [60, 90, 100][random(3)], ...random(4) ? { width: random(3) && 1 + random(w), height: random(3) ? 0 : 1 + random(h) }
            : { width: 1 + random(w + 9), height: 1 + random(h + 9), fit: "cover", position: { x: random(3) / 2, y: random(3) / 2 } } }];
    });
}

// The first and every fourth one of them for 1/4
function largest(part) {
    const [k, n] = part === 1 ? [1, 1] : part.split("/").map(Number);
    return large.flatMap(([kind, w, h, ...results]) => results.map(options => [kind, w, h, options])).filter((_, i) => i % n === k - 1);
}

const cases = rounds === "large" ? largest(first) : randomCases(+rounds, +first);
await addNoise(() => v, cases);
const shares = {}, named = new Set();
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
console.log(`memory: entries with a name: ${[...named].sort().join(" ")}`);
