// What the SIMD code has to compute, as plain formulas.
//
// prove.mjs proves that the compiled functions of kernels.c do it, for all samples. The solver finds each mistake in the
// code, but none in this file: a formula has to say what the format prescribes.
//
// Each function with underscores in its name is about the one with the same name in kernels.c, which calls the code of the
// package. `prepare` puts unknown samples into memory, and returns the arguments. After the run, the function yields
// pairs, a result and what it should be, or conditions that have to be true.
//
// Everything that a function writes needs a formula, or it is scratch(): it may write there, but nobody looks at it. It
// may read inputs and margins only. These are places behind the inputs which have to exist, whatever they contain.
//
// Some formulas are only right for inputs that a file can lead to. relies() says which code makes sure of that, and the
// proof fails when it changes.
//
// definitions.mjs proves that some of the formulas for WebP and PNG are what the definitions of the formats in Lean say.
//
// Terms have methods instead of operators, see z3.mjs: a.add(b) for a + b.
import * as random from "./random.mjs";
import { Fraction } from "./fraction.mjs";
import { ACROSS, DOWN, strengthError } from "./jpeg-errors.mjs";
import { Assumption, Limit, Near, Real, Share, Weighted, checkOpposite, cosine, root, turned } from "./reals.mjs";
import { ABOVE, FLOATS, IN, LANES, LAST, MORE, OUT, absolute, clamp, extended, join, lowest, lowFloat, split, term } from "./symbolic.mjs";
import {
    And, BitVec, BitVecVal, BoolVal, Concat, Extract, FPVal, If, Implies, LShR, Not, Op, Or, SignExt, Solver, Sum, UDiv, UGE, UGT, ULE, ULT, URem, ZeroExt, fpBVToFP, fpEQ, fpGEQ, fpGT, fpLEQ, fpLT, fpToIEEEBV, isFalse, isFloatNumber, isTerm, simplify, substitute,
} from "./z3.mjs";

export const CLOSE = 0.5001; // How far a rounded number may be away: a tiny bit more than half, because factors or floats aren't exact

export const PROOFS = [];

// The arguments of a case in the name of its proof
const inWords = x => Array.isArray(x) ? `(${x.map(inWords).join(", ")})` : typeof x === "string" ? `'${x}'`
    : typeof x === "object" ? `{${Object.entries(x).map(([key, value]) => `${key}: ${inWords(value)}`).join(", ")}}` : String(x);

/** A proof for each case, whose values f gets. name: the function of the subject that it is about */
export const casesOf = (subject, cases, f, name = f.name) => cases.map(values => ({
    title: `${f.name}${values.length ? inWords(values) : ""}${values.part ? ` part ${values.part[0] + 1} of ${values.part[1]}` : ""}`, subject, name, f, values,
}));

export const RELIES = [];

/** With this, a proof knows how large the smaller one of two numbers can be, see keepLimits() in symbolic.mjs. */
const KEEP_LIMITS = "keep limits";

/** Cases in parts, because the memory of z3 is too small for all ways of one together. Each part goes through all ways, but
 * proves only its own ones: the first part the ways 0, count, 2 * count and so on. */
const inParts = (count, cases) => cases.flatMap(values => many(count, i => Object.assign([...values], { part: [i, count] })));

/** Run a function for each case. It gets what it needs to execute a function of the subject. It yields pairs of results
 * and formulas, or conditions. There can be KEEP_LIMITS and relies() in front of it. */
function proof(subject, cases, ...rest) {
    const f = rest.pop(), limits = rest.includes(KEEP_LIMITS);
    PROOFS.push(...casesOf(subject, cases, f).map(x => ({ ...x, limits })));
    for (const code of rest) if (code !== KEEP_LIMITS) RELIES.push([f.name, ...code]);
}

/** A proof is only useful as long as a file of the package has this text, whatever its spaces are. */
const relies = (file, text) => [file, text];

/* ---- Lists ---- */

/** f(0), f(1) and so on */
export const many = (count, f) => Array.from({ length: Math.max(count, 0) }, (_, i) => f(i));
/** The numbers from a first one up to an end */
export const range = (start, end, step = 1) => many(Math.ceil((end - start) / step), i => start + i * step);
/** The first ones of all lists, then the second ones and so on, as long as all lists have one */
export const zip = (...lists) => many(Math.min(...lists.map(list => list.length)), i => lists.map(list => list[i]));
/** Each i-th member from a first one on */
const every = (list, first, step) => list.filter((_, i) => i >= first && (i - first) % step === 0);
/** All pairs of the members of two lists */
const pairs = (a, b) => a.flatMap(x => b.map(y => [x, y]));
/** How many are missing up to a multiple of a number */
const upTo = (n, size) => (size - n % size) % size;

/* ---- Terms ---- */

/** Unknown numbers in memory. used: they have less bits, with the sign. margin: how many bytes behind them the code may
 * read, too. */
export function samples(machine, name, address, count, bits = 8, { used = 0, margin = 0 } = {}) {
    let values = many(count, i => machine.unknown(`${name}${i}`, used || bits));
    if (used) values = values.map(value => SignExt(bits - used, value));
    machine.write(address, values, bits);
    machine.margin(address + count * bits / 8, margin);
    return values;
}

/** The code keeps something in this static variable that nobody has to look at. */
function leave(machine, name) {
    // The map of a module without constants has no names. All variables are in front of the stack.
    const { variables, stack } = machine.module, { start, size } = variables.size ? variables.get(name) : { start: 1024, size: stack.start - 1024 };
    machine.scratch(start, size);
}

/** A sample as a number that has room for calculations */
export const whole = x => isTerm(x) ? ZeroExt(32 - x.size, x) : x;
export const signed = x => SignExt(32 - x.size, x);

const word = x => BitVecVal(x, 32);
export const byte = x => BitVecVal(x, 8);

/** Results as the numbers that the code goes on with. So the solver sees that later results depend on nothing else. */
const usedLater = results => results.map(x => extended(x, 32));

export const low8 = x => Extract(7, 0, x);
const low16 = x => Extract(15, 0, x);

/** A number, or the nearest one from low to high */
const limited = (x, low, high) => If(x.lt(low), low, If(x.gt(high), high, x));
/** Whether a number is from low to high */
const within = (x, low, high) => And(x.ge(low), x.le(high));

/** The nearest value of a sample */
export const pixel = x => low8(limited(x, 0, 255));

const magnitude = x => If(x.lt(0), x.neg(), x);

/** An entry of a table. The last one belongs to all larger numbers, too. */
export const chosen = (index, values) => values.slice(0, -1).reduceRight((result, value, i) => If(index.eq(i), value, result), values.at(-1));

/** The bytes of a pixel, the lowest one first */
const parts = x => range(0, x.size, 8).map(i => Extract(i + 7, i, x));

/* ---- PNG: https://www.w3.org/TR/png-3/ ---- */

const GRAY = 0, RGB = 2, PALETTE = 3, GRAY_ALPHA = 4, RGBA = 6;
const CHANNELS = { [GRAY]: 1, [RGB]: 3, [PALETTE]: 1, [GRAY_ALPHA]: 2, [RGBA]: 4 };
const DEPTHS = [[GRAY, [1, 2, 4, 8, 16]], [RGB, [8, 16]], [PALETTE, [1, 2, 4, 8]], [GRAY_ALPHA, [8, 16]], [RGBA, [8, 16]]];
// Rows have so many bytes behind them which the reader may read and write
const PNG_SLACK = 16;
const PNG_HEADER = IN, PNG_COLORS = IN + 0x100, PNG_ALPHAS = IN + 0x800, PNG_LEVELS = IN + 0x1000, PNG_DEEP_LEVELS = 0x150000;
// Instead of all tables for a gamma and samples with 16 bits. Both parts of a sample show that the code takes the level at
// its place.
const DEEP_LEVELS = {
    "gamma, low": sample => isTerm(sample) ? sample.and(255) : sample & 255,
    "gamma, high": sample => isTerm(sample) ? sample.shr(8) : sample >> 8,
};

function paeth(...near) {
    const [a, b, c] = near.map(whole), estimate = a.add(b).sub(c);
    const [pa, pb, pc] = [a, b, c].map(x => If(estimate.sub(x).lt(0), x.sub(estimate), estimate.sub(x)));
    return If(And(pa.le(pb), pa.le(pc)), a, If(pb.le(pc), b, c));
}

const NONE = 0, SUB = 1, UP = 2, AVERAGE = 3, PAETH = 4;
export const FILTERS = [() => word(0), a => whole(a), (_, b) => whole(b), (a, b) => LShR(whole(a).add(whole(b)), 1), paeth];

/** Section 9: the bytes of a row without their filter. Each one depends on those before it. So line, which has the
 * results, is also what they need. Without line, this uses its own ones. */
export function unfiltered(raw, above, line, step, filter) {
    const row = [];
    raw.forEach((x, i) => {
        const [left, corner] = i >= step ? [(line ?? row)[i - step], above[i - step]] : [byte(0), byte(0)];
        row.push(x.add(low8(FILTERS[filter](left, above[i], corner))));
    });
    return row;
}

/** Of 65535, as one of 255. Halves don't exist, because 257 is odd. */
const nearestLevel = (high, low) => low8(UDiv(whole(Concat(high, low)).add(128), 257));

/** Blue, green, red and alpha of a pixel, from the bytes of its row. Section 13.12: of 16 bits, this takes the nearest
 * level with 8 bits. Section 11.3.2.1: pixels with the samples in tRNS are transparent. levels has the colors for a
 * gamma, if there is one. */
function pngPixel(type, depth, line, x, palette, hidden, levels) {
    const channels = CHANNELS[type], size = depth / 8, start = x * channels * size, isDeep = depth === 16;
    let all, same = [];
    if (depth < 8) {
        // The first pixel is in the highest bits.
        const low = 8 - depth - x * depth % 8;
        all = [ZeroExt(8 - depth, Extract(low + depth - 1, low, line[Math.floor(x * depth / 8)]))];
        // All other bits of a sample in tRNS are ignored.
        if (hidden.length && type === GRAY) same = [all[0].eq(hidden[1] % 2 ** depth)];
    } else {
        all = many(channels, c => isDeep ? nearestLevel(line[start + 2 * c], line[start + 2 * c + 1]) : line[start + c]);
        if (hidden.length && type !== PALETTE) same = many(channels, c => many(size, k => line[start + c * size + size - 1 - k].eq(hidden[2 * c + 1 - k]))).flat();
    }
    if (type === PALETTE) return parts(chosen(all[0], palette));
    if (depth < 8) all = [all[0].mul(255 / (2 ** depth - 1))];
    let colors = type & RGB ? all.slice(0, 3).reverse() : Array(3).fill(all[0]);
    if (typeof levels === "function") colors = (type & RGB ? [2, 1, 0] : [0, 0, 0]).map(c => low8(levels(whole(Concat(line.slice(start + 2 * c, start + 2 * c + 2))))));
    else if (levels) colors = colors.map(color => chosen(color, levels));
    const alpha = type & GRAY_ALPHA ? all.at(-1) : same.length ? If(And(same), byte(0), byte(255)) : byte(255);
    return [...colors, alpha];
}

const bigEndian = x => [24, 16, 8, 0].map(by => x >>> by & 255);
const pngHeader = (w, h, type, depth) => [...bigEndian(w), ...bigEndian(h), depth, type, 0, 0, 0];

/** The type, the depth, the number of the first row, its filter and those of the next ones, and special things. Filters
 * only see bytes, so one type for each number of bytes per pixel shows all of them. */
function* pngCases() {
    const all = range(0, 5);
    for (const [type, depths] of DEPTHS) {
        for (const depth of depths) {
            const isUsed = type === RGB || type === RGBA || [[GRAY, 2], [GRAY, 16], [GRAY_ALPHA, 16]].some(x => x[0] === type && x[1] === depth);
            yield* (isUsed ? all : []).map(filter => [type, depth, 1, [filter], ""]);
            yield* (isUsed ? [UP, PAETH] : [NONE]).map(filter => [type, depth, 0, [filter], ""]);
            // The samples of rows with odd numbers are at another place.
            if (isUsed && (depth !== 8)) yield* [SUB, AVERAGE].map(filter => [type, depth, 2, [filter], ""]);
            // The results of a row are what is above the next one.
            yield [type, depth, 1, [NONE, UP], ""];
            if (!(type & GRAY_ALPHA)) yield [type, depth, 1, [NONE], "hidden"];
        }
    }
    for (const type of [RGB, RGBA]) {
        // Two or four rows with one of the last filters are done at the same time.
        yield* [[PAETH, PAETH], [PAETH, PAETH, PAETH], [UP, PAETH], [PAETH, UP], [AVERAGE, AVERAGE], [AVERAGE, PAETH]].map(filters => [type, 8, 1, filters, ""]);
        yield* [PAETH, AVERAGE].map(filter => [type, 8, 0, [filter, filter], ""]);
        yield* pairs([0, 1], [PAETH, AVERAGE]).map(([y, filter]) => [type, 8, y, Array(4).fill(filter), ""]);
        // One before or behind them, or a fourth filter that keeps them apart.
        yield* [[UP, ...Array(4).fill(PAETH)], Array(5).fill(AVERAGE), [PAETH, PAETH, PAETH, UP]].map(filters => [type, 8, 1, filters, ""]);
        // Each of the four can have either filter. The two uniform cases are above.
        for (let mask = 1; mask < 15; mask++) {
            const filters = many(4, i => mask & (1 << i) ? PAETH : AVERAGE);
            yield* [0, 1].map(y => [type, 8, y, filters, ""]);
        }
        yield [type, 8, 1, [PAETH, AVERAGE, PAETH, AVERAGE], "one span"];
    }
    // One or two spans of 16 and the pixel after them. Leave every difference and every byte above independent:
    // the proof must find out from the tests of the code when repeating a pixel or copying the upper row is right.
    for (const filters of [[SUB], [PAETH], [AVERAGE], [PAETH, PAETH], [AVERAGE, AVERAGE], Array(4).fill(PAETH)]) {
        yield [RGBA, 8, 1, filters, "one span"];
        yield [RGBA, 8, 1, filters, "two spans"];
    }
    // The last of these takes 15 minutes, and more with the average. For four rows, that and RGB only have one span.
    yield [RGBA, 8, 1, Array(4).fill(AVERAGE), "one span"];
    yield* [0, 1].map(y => [RGB, 8, y, Array(4).fill(PAETH), "one span"]);
    yield [RGB, 8, 1, Array(4).fill(AVERAGE), "one span"];
    // The second or the third of them has another filter.
    yield* [[PAETH, UP, UP, UP], [PAETH, PAETH, UP, UP]].map(filters => [RGB, 8, 1, filters, ""]);
    // They wait for others if all four could go together. The last number says how many of them don't.
    yield* [[[PAETH], "more"], [[PAETH, PAETH], "half"], [Array(3).fill(PAETH), "more"], [Array(3).fill(PAETH), "begins same"]].map(([filters, special]) => [RGB, 8, 1, filters, special, 0]);
    yield* [[[PAETH, UP], "half", 2], [[PAETH, PAETH, UP], "more", 3], [Array(3).fill(PAETH), "begins other", 2]].map(([filters, special, done]) => [RGB, 8, 1, filters, special, done]);
    yield* [2, 4].map(rows => [RGB, 8, 1, Array(rows).fill(PAETH), "hidden"]);
    // The samples of rows with even numbers are at another place.
    yield* [[GRAY, 8], [GRAY, 16], [RGB, 16]].map(([type, depth]) => [type, depth, 0, [NONE], "hidden"]);
    // The compiler has a loop for 16 and more pixels with one byte. Whether they are hidden leads to too many ways, so all
    // except for one are, or none of them. The one that can be different is each of them in turn, and all samples are
    // independent. So the proof fails if the code looks at the sample of another pixel.
    yield* pairs([8, 16], ["others hidden", "others shown"]).map(([depth, special]) => [GRAY, depth, 1, [NONE], special]);
    // A gamma. The filters need the samples as they were then.
    yield* pairs([RGB, RGBA], all).map(([type, filter]) => [type, 8, 1, [filter], "gamma"]);
    yield* pairs([GRAY, RGB, GRAY_ALPHA, RGBA], [...Object.keys(DEEP_LEVELS).entries()]).map(([type, [y, special]]) => [type, 16, y, [NONE], special]);
    // The next row isn't there yet, or no row is missing.
    yield* [[], [UP]].map(filters => [RGB, 8, 1, filters, "more"]);
    yield [RGB, 8, 1, [], ""];
    // Through a ring of eight rows to the resizer, up to the last row. The last one of the ring has the same filter as the
    // next one, or as the one before it, too.
    yield [RGB, 8, 504, Array(9).fill(PAETH), "resized"];
    yield [RGBA, 8, 504, [UP, ...Array(8).fill(PAETH)], "resized"];
    // Some of them can be the same as the one before.
    yield [GRAY_ALPHA, 8, 504, [NONE, NONE, UP, SUB, SUB, UP, NONE, SUB, SUB], "resized"];
    // The last rows, some of which can be the same as the one before
    yield [GRAY, 8, 510, [UP, NONE, NONE], "resized"];
    yield [GRAY, 16, 511, [UP, NONE], "resized"];
    // The only one of a wide picture
    yield [GRAY, 1, 0, [UP], "wide"];
    // Less entries than an index can mean. Those without one are black.
    yield* [1, 2, 4, 8].map(depth => [PALETTE, depth, 1, [NONE], "few"]);
    // Up to 16 colors have a faster way. The samples of rows have two places.
    yield* [1, 2].map(y => [PALETTE, 8, y, [NONE], "ten"]);
}

/** The code repeats its steps for 4 pixels, 2 pixels, 16 or 32 bytes or one byte. For the filters with a chain, the
 * compiler repeats them for four bytes. */
function pngWidths(type, depth, filters, special) {
    const count = filters.length, isPalette = type === PALETTE;
    if (special === "one span") return [16 + count - 1, 16 + count];
    if (special === "two spans") return [32 + count];
    if (special === "hidden" && depth === 8 && type === RGB) return count > 2 ? [2, 5] : count > 1 ? [1, 5] : [1, 2, 4, 5, 17];
    if (special === "wide") return [513];
    // Rows with four pixels and more go four at a time, if they are there, and if the ring has room for them.
    if (special === "half" || special === "resized" && type === RGBA) return [2, 4];
    // The data of rows is compared in groups of 64 and of four bytes.
    if (special === "resized" && type === GRAY && depth === 8) return [2, 7, 66];
    // Each hidden pixel has several ways through the code.
    if (special || isPalette && depth === 8) return /^(resized|gamma)/.test(special) ? [2] : special.startsWith("others") || isPalette && special ? [16, 17] : [1, 2];
    if (depth < 8) return [...range(1, 8 / depth + 2), 16 / depth + 1, ...[SUB, AVERAGE, PAETH].includes(filters[0]) ? range(4, 10).map(n => 8 * n / depth) : []];
    // Each of four rows is a pixel ahead of the next one, and the first four of a row follow when all have begun.
    if (count > 3) return [1, 2, 4, 7, 9];
    if (count > 1) return [1, 2, 5];
    if (depth === 8 && (type === RGB || type === RGBA)) return [1, 2, 3, 4, 5, 8, 9];
    if (depth === 16) return [1, 2, 3, 5, ...type === GRAY ? [9, 28] : []];
    return [1, 2, 3, Math.floor(Math.floor(128 / CHANNELS[type]) / depth) + 1];
}

/** The palette of a file, and what is transparent. Returns how many entries the palette has. */
function pngColors(m, type, depth, special, level) {
    m.palette = [];
    m.hidden = [];
    if (type !== PALETTE) {
        if (special === "hidden" || special.startsWith("others")) {
            m.hidden = depth < 8 ? [0xff, 0xf0 | level] : samples(m, "hidden", PNG_ALPHAS, 2 * CHANNELS[type]);
            m.write(PNG_ALPHAS, m.hidden);
        }
        return 0;
    }
    const all = 2 ** depth, entries = special === "few" ? Math.floor(all * 2 / 3) : special === "ten" ? 10 : all;
    const rgb = samples(m, "palette", PNG_COLORS, 3 * entries);
    // tRNS has the alphas of some entries, or of all.
    if (special) m.hidden = samples(m, "alpha", PNG_ALPHAS, entries - (special === "few" ? 1 : 0));
    m.palette = many(all, i => i < entries ? Concat(m.hidden[i] ?? byte(255), ...rgb.slice(3 * i, 3 * i + 3)) : word(0xff000000));
    return entries;
}

/** Whether a gray sample with one or two bytes is the transparent one, whose lowest bytes count */
const isKey = (sample, hidden) => And(sample.map((x, k) => x.eq(hidden[2 - sample.length + k])));

/** Whether all of these conditions are true, or all of them false. Nobody knows about number `free`. */
export const sameExcept = (free, conditions, value) => And(conditions.toSpliced(free, 1).map(is => value ? is : Not(is)));

/** The bytes that the file has for a row of finished pixels. They begin with red, pixels in memory with blue. */
const stored = (pixels, size, step) => many(size, k => pixels[4 * Math.floor(k / step) + (6 - k % step) % 4]);

// The reader refuses these headers before looking for a palette or any rows.
proof("PNG", [
    [7, 8, 1, 1, 422], [PALETTE, 16, 1, 1, 422], [GRAY, 3, 1, 1, 422],
    [RGBA, 8, 0, 1, 422], [RGBA, 8, 1, 0, 422], [RGB, 8, 8193, 1, 413], [RGB, 8, 1, 8193, 413],
], function* png_rows(execute, type, depth, w, h, status) {
    const prepare = m => {
        m.write(PNG_HEADER, pngHeader(w, h, type, depth));
        return [PNG_HEADER, ...Array(12).fill(0)];
    };
    for (const m of execute(prepare)) {
        yield [m.returned, status];
        yield [m.read(LAST, 1, 32)[0], LAST + 16]; // all_free() and no allocation
    }
});

// Pixels from the header, the palette and the decompressed rows of a file
proof("PNG", [...pngCases()], function* png_rows(execute, type, depth, y, filters, special, finished = filters.length) {
    const direct = (type === RGB || type === RGBA) && depth === 8 && special !== "gamma", channels = CHANNELS[type];
    // The filter of the next row can be there, too.
    const next = { "begins same": PAETH, "begins other": UP }[special];
    const step = Math.max(channels * depth / 8, 1), count = filters.length, resized = OUT + 0x8000, ring = special === "resized" || special === "wide";
    for (const w of pngWidths(type, depth, filters, special)) {
        const stride = 4 * w + (ring ? PNG_SLACK : 0), size = Math.ceil(w * channels * depth / 8);
        // The samples of rows with even numbers, and those with odd ones
        const line = y => ABOVE + y % 2 * (size + 1 + PNG_SLACK);
        // Hidden gray levels with few bits are numbers here, because the reader looks them up in the table. For some rows,
        // this is the pixel that can be different.
        for (const level of special === "hidden" && type === GRAY && depth < 8 ? range(0, 2 ** depth) : special.startsWith("others") ? range(0, w) : [0]) {
            const prepare = m => {
                m.write(PNG_HEADER, pngHeader(w, special === "resized" ? 513 : y + count + ({ more: 1, half: 2 }[special] ?? (next === undefined ? 0 : 1)), type, depth));
                const entries = pngColors(m, type, depth, special, level);
                m.levels = special === "gamma" ? samples(m, "level", PNG_LEVELS, 256) : DEEP_LEVELS[special];
                if (DEEP_LEVELS[special]) m.table(PNG_DEEP_LEVELS, 1 << 16, m.levels);
                m.raw = filters.map((filter, i) => {
                    const at = MORE + i * (size + 1);
                    m.write(at, [filter]);
                    return samples(m, `raw${i}_`, at + 1, size);
                });
                if (special.startsWith("others")) m.assumed = [sameExcept(level, many(w, x => isKey(m.raw[0].slice(x * step, (x + 1) * step), m.hidden)), special === "others hidden")];
                m.margin(MORE + count * (size + 1), PNG_SLACK);
                if (next !== undefined) m.write(MORE + count * (size + 1), [next]);
                // What is above the first row
                m.above = Array(size).fill(byte(0));
                if (y && direct) m.above = stored(samples(m, "above", OUT + (ring ? (y - 1) % 8 : y - 1) * stride, 4 * w), size, step);
                else if (y) m.above = samples(m, "above", line(y - 1), size);
                // If the next row is the same, the resizer gets this one again.
                if (y && ring && !direct) m.write(OUT + (y - 1) % 8 * stride, many(w, x => pngPixel(type, depth, m.above, x, m.palette, m.hidden, m.levels)).flat());
                // Behind a row, this is what the next ones contain so far.
                if (direct) m.margin(OUT, (ring ? 8 : y + count) * stride + PNG_SLACK);
                // What the reader asks for, and what it may leave behind rows
                m.scratch(LAST, 0xa000);
                for (const k of direct ? [] : [0, 1]) {
                    // The row above the first one is only zeros. Of many rows, the last two remain.
                    const used = !ring && (y || !k) ? size : 0;
                    m.scratch(line(k) + used, size - used + 1 + PNG_SLACK);
                    m.margin(line(k) + size, 1 + PNG_SLACK);
                }
                if (ring) m.scratch(OUT, 8 * stride);
                else m.scratch(OUT + (y + count) * stride, PNG_SLACK);
                return [PNG_HEADER, PNG_COLORS, entries, PNG_ALPHAS, m.hidden.length, y, MORE, count, ABOVE, OUT,
                    ring ? resized : 0, !m.levels ? 0 : depth === 16 ? PNG_DEEP_LEVELS : PNG_LEVELS, next === undefined ? 0 : 1];
            };
            for (const m of execute(prepare)) {
                yield [m.returned, y + finished];
                let { above } = m;
                for (const [i, filter] of filters.slice(0, finished).entries()) {
                    const pixels = m.read(ring ? resized + i * 4 * w : OUT + (y + i) * stride, 4 * w);
                    const row = direct ? stored(pixels, size, step) : ring ? unfiltered(m.raw[i], above, null, step, filter) : m.read(line(y + i), size);
                    if (direct || !ring) yield* zip(row, unfiltered(m.raw[i], above, row, step, filter));
                    for (let x = 0; x < w; x++) yield* zip(pixels.slice(4 * x, 4 * x + 4), pngPixel(type, depth, row, x, m.palette, m.hidden, m.levels));
                    above = row;
                }
            }
        }
    }
});

// Whether a pixel is not opaque
proof("PNG", [[RGB], [RGBA]], function* png_alpha(execute, type) {
    for (const w of range(1, 10)) {
        const prepare = m => {
            m.write(IN, pngHeader(w, 1, type, 8));
            m.pixels = samples(m, "x", OUT, 4 * w);
            m.scratch(LAST, 0x4000);
            return [IN, OUT];
        };
        for (const m of execute(prepare)) yield [m.returned, type === RGBA ? oneIf(Or(every(m.pixels, 3, 4).map(alpha => alpha.ne(255)))) : 0];
    }
});

/* ---- Writing PNG: the same specification, RFC 1950 and RFC 1952 ---- */

const oneIf = condition => If(condition, word(1), word(0));

/** The bytes of a pixel in the file. In a gray picture, all colors are the same. */
const fileSamples = (kind, pixel) => [...kind & RGB ? pixel.slice(0, 3).reverse() : pixel.slice(0, 1), ...kind & GRAY_ALPHA ? pixel.slice(3) : []];

const fours = list => many(list.length / 4, i => list.slice(4 * i, 4 * i + 4));
const sixteens = list => many(list.length / 16, i => list.slice(16 * i, 16 * i + 16));

// Section 9: a byte minus its prediction from the same byte of the pixel on the left, above, and above that one. There are
// zeros around the picture.
proof("MAKE_PNG", [GRAY, RGB, GRAY_ALPHA, RGBA].flatMap(kind => range(0, 5).flatMap(filter => [0, 1].flatMap(y => [...range(1, 9), 11, 12]
    .filter(w => (y || filter === NONE || filter === SUB) && (kind === RGBA || [1, 4, 6].includes(w))).map(w => [kind, filter, y, w])))),
relies("png-writer.c", `
    w->filter = y + i ? choose_filter(row_above(w, y + i), w->stride, width, -1, 1) : SUB;
    at[0] = y + i || !w->filter ? w->filter : SUB;`),
function* png_filtered(execute, kind, filter, y, w) {
    const step = CHANNELS[kind];
    const prepare = m => {
        m.rows = many(y + 1, k => samples(m, `p${k}_`, IN + 4 * w * k, 4 * w));
        m.scratch(OUT + step * w, 16);
        return [IN, w, y + 1, y, kind, filter, OUT];
    };
    const nothing = Array(4 * w).fill(byte(0));
    for (const m of execute(prepare)) {
        const [here, above] = [m.rows[y], y ? m.rows[y - 1] : nothing].map(row => [...Array(step).fill(byte(0)), ...fours(row).flatMap(pixel => fileSamples(kind, pixel))]);
        for (const [i, result] of m.read(OUT, step * w).entries()) yield [result, here[step + i].sub(low8(FILTERS[filter](here[i], above[step + i], above[i])))];
    }
});

proof("MAKE_PNG", [1, 2, 3, 4, 5, 6, 16, 17, 21, 32].map(n => [n]), function* png_plain(execute, n) {
    const prepare = m => {
        m.pixels = samples(m, "p", IN, 4 * n);
        return [IN, n];
    };
    for (const m of execute(prepare)) {
        const pixels = fours(m.pixels), opaque = And(pixels.map(([, , , a]) => a.eq(255))), gray = And(pixels.map(([b, g, r]) => And(b.eq(g), g.eq(r))));
        yield [m.returned, oneIf(opaque).add(oneIf(gray).mul(2))];
    }
});

// Section 7.2: the first index is in the highest bits. What is behind the row can be anything here, since nobody needs the
// rest of the last byte.
proof("MAKE_PNG", pairs([1, 2, 4], [1, 2, 3, 7, 8, 9, 15, 16, 17, 31, 33, 49]), function* png_packed(execute, depth, w) {
    const size = Math.ceil(w * depth / 8), each = 8 / depth;
    const prepare = m => {
        m.indices = many(w, x => ZeroExt(8 - depth, m.unknown(`i${x}`, depth)));
        m.write(IN, [...m.indices, ...Array(15).fill(byte(0))]);
        m.scratch(OUT + size, Math.ceil(w / 16) * 2 * depth - size);
        return [IN, w, depth, OUT];
    };
    for (const m of execute(prepare)) {
        for (const [i, result] of m.read(OUT, size).entries()) {
            yield [result, m.indices.slice(i * each, i * each + each).map((x, k) => x.shl(8 - depth - depth * k)).reduce((a, b) => a.or(b))];
        }
    }
});

const CRC = 0xedb88320; // x^0 + ... + x^26 of the polynomial. The highest bit belongs to x^0, and x^32 is the one that is left out.

/** The remainder after one more bit, which is zero */
const crcStep = crc => LShR(crc, 1).xor(If(crc.and(1).eq(1), word(CRC), 0));

/** The remainder after more zeros. This is the sum of those of its parts, because each step has this property. The bits
 * above the lowest ones only move. */
function crcLater(crc, bits) {
    let result = bits < 32 ? LShR(crc, bits) : word(0);
    for (const low of range(0, bits, 4)) {
        let remainders = many(16, x => word(x * 2 ** low));
        for (let i = 0; i < bits; i++) remainders = remainders.map(x => simplify(crcStep(x)));
        result = result.xor(chosen(LShR(crc, low).and(15), remainders));
    }
    return result;
}

// A checksum is a remainder for P(x). In polynomials of bits, P(x^32) = P(x)^32, so the remainder for P(x^32) has the same
// one. It is a division of words of 32 bits, whose quotient has a word for each power of x^32.
proof("CHECKSUMS", [[16], [24], [40]], function* crc_folded(execute, vectors) {
    const powers = range(0, 32).filter(i => CRC >>> i & 1).map(i => 31 - i), all = [32, ...powers];
    // P(x)^2 = P(x^2) if 1 + 1 = 0. This checks it without that rule.
    const square = pairs(all, all).reduce((sum, [a, b]) => sum ^ 1n << BigInt(a + b), 0n);
    if (square !== all.reduce((sum, power) => sum | 1n << BigInt(2 * power), 0n)) throw new Error("this is no polynomial of bits");
    const prepare = m => {
        m.crc = m.unknown("crc", 32);
        m.words = samples(m, "w", IN, 4 * vectors, 32);
        return [m.crc, IN, vectors, OUT];
    };
    for (const m of execute(prepare)) {
        const words = m.words.with(0, m.words[0].xor(m.crc));
        for (let k = 0; k < words.length - 32; k++) for (const power of powers) words[k + 32 - power] = words[k + 32 - power].xor(words[k]);
        yield* zip(m.read(OUT, 32, 32), words.slice(-32));
    }
});

// RFC 1952, section 8. A byte is added to the lowest bits, and is there for 8 steps. With four of them, it doesn't matter
// whether a byte is added at its time, or as many steps earlier behind the ones before it.
proof("CHECKSUMS", range(0, 10).map(n => [n]), function* crc_bytes(execute, n) {
    const a = BitVec("a", 32), b = BitVec("b", 32);
    yield crcStep(a.xor(b)).eq(crcStep(a).xor(crcStep(b)));
    yield Implies(a.and(1).eq(0), crcStep(a).eq(LShR(a, 1)));
    const prepare = m => {
        m.crc = m.unknown("crc", 32);
        m.data = samples(m, "x", IN, n);
        return [m.crc, IN, n];
    };
    for (const m of execute(prepare)) {
        let { crc, data: rest } = m;
        for (; rest.length >= 4; rest = rest.slice(4)) crc = crcLater(crc.xor(Concat(rest.slice(0, 4).reverse())), 32);
        for (const x of rest) crc = crcLater(crc.xor(whole(x)), 8);
        yield [m.returned, crc];
    }
});

// RFC 1950, section 8.2: the sum of all bytes, and the sum of these sums. It doesn't matter how often one takes the
// remainder.
proof("CHECKSUMS", [0, 1, 2, 4, 5, 15, 16, 32, 48, 352, 368].map(n => [n]), function* adler_bytes(execute, n) {
    const prepare = m => {
        m.data = samples(m, "x", IN, n);
        m.sums = ["a", "b"].map(name => m.unknown(name, 16));
        m.assumed = m.sums.map(x => ULT(x, 65521));
        return [Concat(m.sums.toReversed()), IN, n];
    };
    const s = BitVec("s", 32);
    yield s.mul(16).eq(s.shl(4));
    for (const m of execute(prepare)) {
        let [a, b] = m.sums.map(whole);
        for (const start of range(0, n, 352)) {
            const data = m.data.slice(start, start + 352).map(whole), first = a, before = b, rows = Math.floor(data.length / 16);
            for (const x of data) {
                a = a.add(x);
                b = b.add(a);
            }
            if (!rows) continue;
            // The solver needs help for the sum of the sums: each byte counts as often as there are rows from its own one on,
            // times 16, but less often by its place in the row.
            const often = first.mul(rows).add(Sum(data.map((x, i) => x.mul(rows - Math.floor(i / 16))))), less = Sum(data.map((x, i) => x.mul(i % 16)));
            yield b.eq(before.sub(less).add(often.mul(16)));
            [a, b] = [a, before.sub(less).add(often.shl(4))].map(x => URem(x, 65521));
        }
        yield [m.returned, URem(b, 65521).shl(16).or(URem(a, 65521))];
    }
});

/* ---- JPEG: jdcolor.c, jdsample.c and jidctint.c of libjpeg ---- */

const fixed = x => Math.floor(x * 65536 + 0.5);

proof("JPEG", [[0], [1]], function* jpeg_color(execute, gray) {
    for (const n of range(0, 18)) {
        const prepare = m => {
            m.planes = [["y", IN], ["u", ABOVE], ["v", MORE]].map(([name, at]) => samples(m, name, at, n, 8, { margin: 7 }));
            return [OUT, IN, gray ? 0 : ABOVE, MORE, n];
        };
        for (const m of execute(prepare)) {
            const out = m.read(OUT, 4 * n);
            for (const [i, [y, u, v]] of zip(...m.planes.map(plane => plane.map(whole))).entries()) {
                const [cb, cr] = [u, v].map(x => gray ? word(0) : x.sub(128)), half = gray ? 0 : 1 << 15;
                const color = (blue, red) => pixel(y.add(cb.mul(blue).add(cr.mul(red)).add(half).shr(16)));
                yield [out[4 * i], color(fixed(1.772), 0)];
                yield [out[4 * i + 1], color(-fixed(0.34414), -fixed(0.71414))];
                yield [out[4 * i + 2], color(0, fixed(1.402))];
                yield [out[4 * i + 3], 255];
            }
        }
    }
});

proof("JPEG", [[0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]], function* jpeg_enlarge(execute, wide, far, below) {
    for (const n of [...range(0, 18), 24, 25, 32, 33, 40]) {
        const prepare = m => {
            [m.near, m.far] = [["near", IN], ["far", ABOVE]].map(([name, at]) => samples(m, name, at, n, 8, { margin: 7 }));
            m.scratch(OUT + (n << wide), 16);
            // Room for sums, which the code also reads before it is full
            m.scratch(LAST, 2 * (n + 24));
            m.margin(LAST, 2 * (n + 24));
            return [OUT, IN, far ? ABOVE : 0, n, wide, below, LAST];
        };
        for (const m of execute(prepare)) {
            const near = m.near.map(whole), more = m.far.map(whole), sums = far ? near.map((a, i) => a.mul(3).add(more[i])) : near;
            const out = m.read(OUT, n << wide);
            if (!wide) {
                yield* sums.map((s, i) => [out[i], low8(s.add(1 + below).shr(2))]);
                continue;
            }
            for (const [i, s] of sums.entries()) {
                const before = sums[i - 1] ?? s, after = sums[i + 1] ?? s;
                yield [out[2 * i], low8(far ? s.mul(3).add(before).add(8).shr(4) : s.mul(3).add(before).add(1).shr(2))];
                yield [out[2 * i + 1], low8(far ? s.mul(3).add(after).add(7).shr(4) : s.mul(3).add(after).add(2).shr(2))];
            }
        }
    }
});

// Rows which are red, green and blue already
proof("JPEG", [[]], function* jpeg_join(execute) {
    for (const n of [...range(0, 19), 31, 32, 33]) {
        const prepare = m => {
            m.planes = [["r", IN], ["g", ABOVE], ["b", MORE]].map(([name, at]) => samples(m, name, at, n, 8, { margin: 15 }));
            return [OUT, IN, ABOVE, MORE, n];
        };
        for (const m of execute(prepare)) yield* zip(m.read(OUT, 4 * n), zip(...m.planes).flatMap(([r, g, b]) => [b, g, r, 255]));
    }
});

// Files from Adobe have the light that remains, others have ink. color_row() turns YCCK into RGB, which libjpeg inverts to
// get CMY.
proof("JPEG", [[0, 0], [255, 255], [255, 0]],
    relies("jpeg-reader.c", "ink_row(out, color_samples(r, 3, y), r->out_w, r->space == YCCK || !r->adobe ? 255 : 0, r->adobe ? 0 : 255)"),
    function* jpeg_ink(execute, colors, blacks) {
        for (const n of range(0, 10)) {
            const prepare = m => {
                m.colors = samples(m, "color", OUT, 4 * n);
                m.black = samples(m, "black", IN, n, 8, { margin: 3 });
                return [OUT, IN, n, colors, blacks];
            };
            for (const m of execute(prepare)) {
                const out = m.read(OUT, 4 * n);
                for (let i = 0; i < n; i++) {
                    for (let c = 0; c < 3; c++) {
                        const exact = whole(m.colors[4 * i + c].xor(colors)).mul(whole(m.black[i].xor(blacks)));
                        yield [whole(out[4 * i + c]), UDiv(exact.add(127), 255)];
                    }
                    yield [out[4 * i + 3], 255];
                }
            }
        }
    });

/** One pass of jidctint.c */
function islow(x, half, shift) {
    const z = x[2].add(x[6]).mul(4433), low = z.sub(x[6].mul(15137)), high = z.add(x[2].mul(6270));
    const sum = x[0].add(x[4]).mul(8192), rest = x[0].sub(x[4]).mul(8192);
    const even = [sum.add(high), rest.add(low), rest.sub(low), sum.sub(high)];
    const [t0, t1, t2, t3] = [x[7], x[5], x[3], x[1]], z5 = t0.add(t2).add(t1.add(t3)).mul(9633);
    const z1 = t0.add(t3).mul(-7373), z2 = t1.add(t2).mul(-20995), z3 = t0.add(t2).mul(-16069).add(z5), z4 = t1.add(t3).mul(-3196).add(z5);
    const odd = [t3.mul(12299).add(z1).add(z4), t2.mul(25172).add(z2).add(z3), t1.mul(16819).add(z2).add(z4), t0.mul(2446).add(z1).add(z3)];
    return [...even.map((e, i) => e.add(odd[i])), ...even.map((e, i) => e.sub(odd[i])).reverse()].map(x => x.add(half).shr(shift));
}

/** Saturate to 16 bits, as the versions of libjpeg-turbo for SIMD do. */
const short = x => limited(x, -32768, 32767);

/** Whether this way through the code is only for the same numbers here. That is easy where it's true. Where nobody knows it after many
 * steps, the answer is no, and then a proof that needs it is refused. */
function areSame(machine, values, others) {
    using solver = new Solver("QF_BV", 3_000_000);
    solver.add(machine.condition(), Or(zip(values, others).map(([x, other]) => x.ne(other))));
    return solver.check() === "unsat";
}
const isZero = (machine, values) => areSame(machine, values, values.map(() => 0));

/** Whether a condition is always true on this way through the code */
function isCertain(machine, condition) {
    using solver = new Solver("QF_BV", 3_000_000);
    solver.add(machine.condition(), Not(condition));
    return solver.check() === "unsat";
}

proof("JPEG", [[]], function* jpeg_block(execute) {
    const prepare = m => {
        m.coefficients = samples(m, "c", IN, 64, 16);
        m.steps = samples(m, "q", ABOVE, 64, 16);
        return [IN, ABOVE, OUT];
    };
    for (const m of execute(prepare)) {
        // Row h, column v: frequencies. This first adds up the horizontal ones.
        let values = m.coefficients.map((c, i) => c.mul(m.steps[i]));
        // There is a shorter way if only the first 4 x 4 frequencies are used.
        const others = range(0, 64).filter(i => i % 8 > 3 || i > 31);
        if (isZero(m, others.map(i => values[i]))) {
            for (const i of others) {
                yield [values[i], 0];
                values[i] = BitVecVal(0, 16);
            }
        }
        values = values.map(signed);
        const columns = many(8, v => islow(every(values, v, 8), 1 << 10, 11)), out = m.read(OUT, 64);
        for (let x = 0; x < 8; x++) {
            const result = islow(columns.map(column => short(column[x])), 1 << 17, 18);
            for (let y = 0; y < 8; y++) yield [out[8 * y + x], pixel(result[y].add(128))];
        }
    }
});

/** The places of the n x n lowest frequencies of a block, (h, v), and also of its samples, (y, x) */
const squareOf = n => pairs(range(0, n), range(0, n));

/** T.81 section A.3.3, for these frequencies and as many samples: the factors of all frequencies for each sample */
function smallerTransform(n) {
    const one = many(n, x => many(n, h => (h ? cosine((2 * x + 1) * h, 2 * n) : root(Fraction.of(1, 2))).div(2)));
    return squareOf(n).map(([y, x]) => squareOf(n).map(([h, v]) => one[x][h].mul(one[y][v])));
}

// MOST_STRENGTH() of jpeg-pixels.h for less than four samples in a row, and for others
const STRENGTH = 32763, LARGE_STRENGTH = 3800;

/** The usual transforms are only for blocks which aren't too strong: lists of frequencies with a factor each. Without their
 * signs, the products of all levels and steps in a list are at most `most` together. jpeg_row shows that inverse_row()
 * finds all others. */
function strengths(n) {
    const all = squareOf(n), one = Fraction.of(1);
    if (n < 4) return [{ most: STRENGTH, factors: all.map((_, i) => [i, one]) }];
    if (n === 4) return [{ most: 8180, factors: all.map(([h], i) => [i, Fraction.of(h % 2 ? 17072 : 13066, 10000)]) }];
    return many(4, pair => ({ most: LARGE_STRENGTH, factors: all.flatMap(([, v], i) => v >> 1 === pair ? [[i, one]] : []) }));
}

/** Coefficients and steps of such blocks */
function someBlocks(n, count) {
    // A step can also be so large that its level has to be 0. inverse_row() never uses the transform for 8 samples with those.
    const chosen = Object.fromEntries(many(64, i => [`q${i}`, n < 8 && random.often(3) ? 40000 : random.one([1, 2, 3, 10, 30, 80])]));
    const steps = squareOf(n).map(([h, v]) => chosen[`q${8 * h + v}`]);
    for (let b = 0; b < count; b++) {
        for (const { most, factors } of strengths(n)) {
            const reach = random.one([most, 1000, 200]) * 0.97, parts = factors.map(() => random.often(40) ? random.real(0, 1) : 0);
            const total = parts.reduce((sum, x) => sum + x, 1e-9);
            factors.forEach(([i, factor], k) => {
                chosen[`c${b * n * n + i}`] = Math.trunc(random.one([-1, 1]) * reach * parts[k] / total / factor.toNumber() / steps[i]);
            });
        }
        if (n === 8) chosen[`c${b * 64 + 63}`] ||= 1;
    }
    return chosen;
}

// A row of blocks that become n x n samples each. They have to be near the numbers of the definition, not those which
// libjpeg calculates. For n = 8, this is about the longer way through the code. jpeg_block shows that the shorter one has
// the same results.
proof("JPEG", [[1, CLOSE], [2, CLOSE], [4, 0.721], [8, 0.998]], relies("jpeg-pixels.h", "#define MOST_STRENGTH(n) ((n) < 4 ? 32763 : (n) == 6 ? 8000 : 3800)"), function* jpeg_reduce(execute, n, error) {
    const factors = smallerTransform(n);
    for (const blocks of range(0, { 1: 10, 2: 6, 4: 4, 8: 3 }[n])) {
        const stride = blocks * n + 8;
        const prepare = m => {
            const levels = samples(m, "c", IN, blocks * n * n, 16, { margin: 32 }), steps = samples(m, "q", ABOVE, 64, 16);
            m.blocks = many(blocks, b => squareOf(n).map(([h, v]) => signed(levels[(b * n + h) * n + v]).mul(whole(steps[8 * h + v]))));
            m.assumptions = m.blocks.flatMap(block => strengths(n).map(({ most, factors }) => new Assumption(factors.map(([i, factor]) => [factor, block[i]]), most)));
            m.choose = () => someBlocks(n, blocks);
            if (n === 8) m.assumed = every(levels, 63, 64).map(level => level.ne(0));
            for (let y = 0; y < n; y++) m.scratch(OUT + y * stride + blocks * n, 8);
            return [IN, ABOVE, blocks, OUT, stride, n];
        };
        for (const m of execute(prepare)) {
            for (let y = 0; y < n; y++) {
                for (const [x, result] of m.read(OUT + y * stride, blocks * n).entries()) {
                    yield new Near(result, new Real(zip(factors[y * n + x % n], m.blocks[Math.floor(x / n)]), 128), error);
                }
            }
        }
    }
});

/** cos(pi * k / 12) */
function twelfth(k) {
    k %= 24;
    if (k > 12) k = 24 - k;
    if (k > 6) return twelfth(12 - k).neg();
    const [six, two] = [root(6), root(2)];
    return [Fraction.of(1), six.add(two).div(4), root(3).div(2), two.div(2), Fraction.of(1, 2), six.sub(two).div(4), Fraction.of(0)][k];
}

/** The factors of waves 0 to 6 for six samples. Wave 6 only counts if it folds: then it looks like parts of others. */
function sixWaves(folds) {
    const wave = (k, x) => k ? twelfth((2 * x + 1) * k).div(2) : root(Fraction.of(1, 2)).div(2);
    const folded = x => [[4, 267], [2, 100], [0, 63]].reduce((sum, [k, part]) => sum.sub(wave(k, x).mul(Fraction.of(part, 1000))), Fraction.of(0));
    return many(7, k => many(6, x => k < 6 ? wave(k, x) : folds ? folded(x) : Fraction.of(0)));
}

// Blocks with 6 x 6 samples. The first seven rows of a block have the levels, with eight in each. folds: 1 for the columns of the result, 2 for its rows
const SIX_STRENGTH = 8000, SIX_PLACES = pairs(range(0, 7), range(0, 8));
function someSixes(count) {
    const chosen = Object.fromEntries(many(64, i => [`q${i}`, random.one([1, 2, 3, 10, 30, 80])]));
    for (let b = 0; b < count; b++) {
        const reach = random.one([SIX_STRENGTH, 1000, 200]) * 0.97, parts = SIX_PLACES.map(() => random.often(30) ? random.real(0, 1) : 0), total = parts.reduce((sum, x) => sum + x, 1e-9);
        for (const [i, part] of parts.entries()) chosen[`c${64 * b + i}`] = Math.trunc(random.one([-1, 1]) * reach * part / total / chosen[`q${i}`]);
    }
    return chosen;
}
proof("JPEG", [[0, 1.666], [1, 1.916], [2, 1.763], [3, 2.03]], relies("jpeg-pixels.h", "#define MOST_STRENGTH(n) ((n) < 4 ? 32763 : (n) == 6 ? 8000 : 3800)"), function* jpeg_six(execute, folds, error) {
    const across = sixWaves(folds & 1), down = sixWaves(folds & 2);
    const factors = pairs(range(0, 6), range(0, 6)).map(([y, x]) => SIX_PLACES.map(([h, v]) => v > 6 ? Fraction.of(0) : across[h][x].mul(down[v][y])));
    for (const blocks of range(0, 3)) {
        const stride = 6 * blocks + 10;
        const prepare = m => {
            const levels = samples(m, "c", IN, 64 * blocks, 16), steps = samples(m, "q", ABOVE, 64, 16);
            m.blocks = many(blocks, b => SIX_PLACES.map((_, i) => signed(levels[64 * b + i]).mul(whole(steps[i]))));
            m.assumptions = m.blocks.map(block => new Assumption(block.map(x => [Fraction.of(1), x]), SIX_STRENGTH));
            m.choose = () => someSixes(blocks);
            // Two more columns behind the last block
            for (let y = 0; y < 6; y++) m.scratch(OUT + y * stride + 6 * blocks, 2);
            return [IN, ABOVE, blocks, OUT, stride, folds];
        };
        for (const m of execute(prepare)) {
            for (let y = 0; y < 6; y++) {
                for (const [x, result] of m.read(OUT + y * stride, 6 * blocks).entries()) {
                    yield new Near(result, new Real(zip(factors[6 * y + x % 6], m.blocks[Math.floor(x / 6)]), 128), error);
                }
            }
        }
    }
});

/** All levels of a valid file with 8 bits have less than 12 bits (F.1.2.1.1 and F.1.2.2.1). */
const JPEG_LEVEL = 12;

// If inverse_row() is content with the usual transform, no block is stronger than jpeg_reduce assumes. Otherwise it leaves
// the row to strong_row().
proof("JPEG", [[0, 1], [0, 9], [1, 1], [1, 5], [2, 1], [2, 3], [3, 1], [3, 2]], function* jpeg_row(execute, scale, across) {
    const n = 1 << scale, stride = 8 * n + 32, group = 8 / n, all = Math.ceil(across / group) * group;
    const prepare = m => {
        // The usual transform also looks at blocks behind the row, which don't matter.
        m.levels = samples(m, "c", IN, all * n * n, 16, { used: JPEG_LEVEL });
        m.steps = samples(m, "q", ABOVE, 64, 16);
        m.strong = null;
        m.replaced.strong_row = (component, row, out) => m.strong = [row, out];
        m.choose = () => {
            const chosen = someBlocks(n, all);
            if (random.often(50)) chosen[`c${random.some(all) * n * n}`] = 2047;
            // Blocks with few frequencies go a shorter way, see jpeg_block.
            for (let x = 0; n === 8 && x < all; x++) if (random.often(50)) for (const [i, [h, v]] of squareOf(n).entries()) if (h > 3 || v > 3) chosen[`c${64 * x + i}`] = 0;
            if (random.often(50)) chosen[`q${random.one([0, 1, 8, 63])}`] = random.one([1000, 40000]);
            return chosen;
        };
        for (let y = 0; y < n; y++) {
            m.scratch(OUT + y * stride + across * n, (all - across) * n);
            m.scratch(MORE + y * stride, all * n);
        }
        return [IN, ABOVE, across, OUT, MORE, stride, scale];
    };
    for (const m of execute(prepare)) {
        for (let y = 0; y < n; y++) yield* zip(...[OUT, MORE].map(out => m.read(out + y * stride, across * n)));
        if (m.strong) {
            yield* zip(m.strong.map(word), [IN, OUT]);
            continue;
        }
        // The code takes the largest one of several levels for the same step, and the largest sums. If these aren't too large,
        // all others aren't either.
        const levels = m.levels.map(LANES.abs), blocks = many(all, x => levels.slice(x * n * n, (x + 1) * n * n)), steps = squareOf(n).map(([h, v]) => m.steps[8 * h + v]);
        const largest = (lists, choice = LANES.max_u) => zip(...lists).map(same => same.reduce(choice));
        const sumOf = (levels, places) => Sum(places.map(i => extended(levels[i], 32, true).mul(signed(steps[i]))));
        if (n < 4) {
            const most = largest(every(range(0, levels.length), 0, 8).map(i => levels.slice(i, i + 8)));
            yield ULE(Sum(steps.map((step, i) => Sum(every(most, i, n * n).map(level => ZeroExt(48, level))).mul(ZeroExt(48, step)))), STRENGTH);
            continue;
        }
        yield And(steps.map(step => step.ge(0)));
        if (n === 8) {
            const most = largest(blocks.map(block => many(4, pair => sumOf(block, many(16, i => 8 * (i >> 1) + 2 * pair + i % 2)))));
            yield And(most.map(sum => ULE(sum, LARGE_STRENGTH)));
            continue;
        }
        // Four sums for each pair of blocks: both halves of the rows with even and with odd numbers
        const [a, b, c, d] = largest(range(0, all, 2).map(x => {
            const most = largest(blocks.slice(x, x + 2), LANES.max_s);
            return pairs([0, 1], [0, 1]).map(([h, half]) => sumOf(most, many(4, k => 4 * (h + (k & 2)) + 2 * half + (k & 1))));
        })).map(x => ZeroExt(32, x));
        yield ULE(a.add(b).mul(13066).add(c.add(d).mul(17072)), 81800000);
    }
});

// The same for six samples: then jpeg_six is right about the row.
proof("JPEG", [[1, 0], [2, 3]], function* jpeg_six_row(execute, across, folds) {
    const stride = 8 * across + 32;
    const prepare = m => {
        m.levels = samples(m, "c", IN, 64 * across, 16, { used: JPEG_LEVEL });
        m.steps = samples(m, "q", ABOVE, 64, 16);
        m.strong = null;
        m.replaced.strong_row = (component, row, out) => m.strong = [row, out];
        m.choose = () => {
            const chosen = someSixes(across);
            if (random.often(50)) chosen[`c${random.some(across) * 64 + random.some(56)}`] = 2047;
            if (random.often(50)) chosen[`q${random.one([0, 1, 8, 63])}`] = random.one([1000, 40000]);
            return chosen;
        };
        for (let y = 0; y < 6; y++) {
            m.scratch(OUT + y * stride + 6 * across, 2);
            m.scratch(MORE + y * stride, 6 * across + 2);
        }
        return [IN, ABOVE, across, OUT, MORE, stride, folds];
    };
    for (const m of execute(prepare)) {
        for (let y = 0; y < 6; y++) yield* zip(...[OUT, MORE].map(out => m.read(out + y * stride, 6 * across)));
        if (m.strong) {
            yield* zip(m.strong.map(word), [IN, OUT]);
            continue;
        }
        yield And(m.steps.map(step => step.ge(0)));
        // Four sums for two columns each, and the largest one of all blocks
        const levels = m.levels.map(LANES.abs), sums = many(across, b => many(4, pair => Sum(pairs(range(0, 7), [0, 1]).map(([h, i]) => {
            const at = 8 * h + 2 * pair + i;
            return extended(levels[64 * b + at], 32, true).mul(signed(m.steps[at]));
        }))));
        yield ULE(sums.map(([a, b, c, d]) => a.add(c).add(b.add(d))).reduce(LANES.max_u), SIX_STRENGTH);
    }
});

/** The products of all levels and steps together, without their signs. Each one counts up to 2^20. The code for a single
 * level has it with 32 bits, and the solver can't compare other products. */
const strengthOf = (levels, steps) => Sum(zip(levels, steps).map(([level, step]) => {
    const product = (levels.length < 4 ? magnitude(signed(level)) : whole(magnitude(level))).mul(whole(step));
    return If(ULT(product, 1 << 20), product, 1 << 20);
}));

proof("JPEG", [[1], [2], [4], [8]], function* jpeg_strength(execute, n) {
    const prepare = m => {
        [m.levels, m.steps] = [["c", IN], ["q", ABOVE]].map(([name, start]) => samples(m, name, start, n * n, 16));
        return [IN, ABOVE, n];
    };
    for (const m of execute(prepare)) yield [m.returned, strengthOf(m.levels, m.steps)];
});

// Only blocks which are too strong get new samples, from wide_samples(). That function has the frequencies of a block in
// rows as they are here, so its samples are in columns.
proof("JPEG", [[0, 1], [1, 3], [2, 2], [3, 2]], function* jpeg_strong(execute, scale, across) {
    const n = 1 << scale, stride = 8 * n + 32;
    const prepare = m => {
        m.levels = samples(m, "c", IN, across * n * n, 16);
        m.steps = samples(m, "q", ABOVE, 64, 16);
        m.old = many(n, y => samples(m, `old${y}_`, OUT + y * stride, across * n));
        m.found = new Map();
        m.choose = () => {
            const chosen = someBlocks(n, across);
            for (let x = 0; x < across; x++) if (random.often(50)) chosen[`c${x * n * n}`] = 32767;
            return chosen;
        };
        m.replaced.wide_samples = (levels, steps, pitch, size, most, out) => {
            const found = many(n * n, i => m.unknown(`s${m.found.size}_${i}`, 16));
            m.found.set((levels - IN) / (2 * n * n), { steps: m.read(steps, n * n, 16), found, given: [pitch, size, most] });
            m.write(out, found, 16);
        };
        return [IN, ABOVE, across, OUT, stride, scale];
    };
    for (const m of execute(prepare)) {
        const steps = squareOf(n).map(([h, v]) => m.steps[8 * h + v]), out = many(n, y => m.read(OUT + y * stride, across * n));
        for (let x = 0; x < across; x++) {
            const square = m.found.get(x), strength = strengthOf(m.levels.slice(x * n * n, (x + 1) * n * n), steps), most = n < 4 ? STRENGTH : LARGE_STRENGTH;
            yield square ? UGT(strength, most) : Not(UGT(strength, most));
            if (square) yield* zip([...square.steps, ...square.given.map(word)], [...steps, n, n, 255]);
            for (const [i, [row, column]] of squareOf(n).entries()) {
                yield [out[row][n * x + column], square ? low8(square.found[n * column + row]) : m.old[row][n * x + column]];
            }
        }
    }
});

// F.2.2.1: the first coefficient of a block is a difference to the one before of the same component. An MCU has two or four
// blocks of brightness, then one of both colors.
proof("JPEG", pairs([4, 6], [[0, 4], [3, 9], [1, 3]]).map(x => x.flat()), function* jpeg_averages(execute, parts, x, n) {
    const lumas = parts - 2, done = n - n % 4;
    const rowOf = k => k < lumas ? k >> 1 : k - lumas + 2, columnOf = (k, i) => k < lumas ? 2 * (x + i) + k % 2 : x + i;
    const prepare = m => {
        m.sums = samples(m, "sum", ABOVE, 4, 32);
        m.changes = samples(m, "d", IN, n * parts, 16);
        m.old = many(4, row => samples(m, `old${row}_`, OUT + 1024 * row, 2 * (x + n), 16));
        return [OUT, ABOVE, IN, parts, x, n];
    };
    for (const m of execute(prepare)) {
        const rows = m.old.map(row => [...row]), sums = m.sums.map(low16);
        for (let i = 0; i < done; i++) {
            for (let k = 0; k < parts; k++) {
                const component = Math.max(k - lumas + 1, 0);
                sums[component] = sums[component].add(m.changes[i * parts + k]);
                rows[rowOf(k)][columnOf(k, i)] = sums[component];
            }
        }
        yield [m.returned, done];
        for (const [i, row] of rows.entries()) yield* zip(m.read(OUT + 1024 * i, 2 * (x + n), 16), row);
        yield* zip(m.read(ABOVE, 4, 32), sums).map(([sum, now], i) => [sum, done && i < 3 ? whole(now) : m.sums[i]]); // Only 16 bits matter.
    }
});

// F.1.2.2 and figure A.6: a slot has the value of coefficient k of the file in byte 127 - k. The first one follows later.
proof("JPEG", [[1, 1, 1, 0, 1], [2, 2, 1, 1, 2], [3, 1, 1, 0, 1], [3, 4, 6, 5, 2], [1, 3, 4, 2, 1], [2, 3, 3, 0, 1], [1, 0, 1, 0, 1], [2, 0, 1, 0, 1], [3, 0, 1, 0, 1]], function* jpeg_slots(execute, scale, n, parts, from, step) {
    const size = 1 << scale;
    const prepare = m => {
        m.slots = many(n, i => samples(m, `x${i}_`, IN + 128 * (from + 1 + i * parts), 128));
        ["lane_slots", "lanes"].forEach(name => leave(m, name));
        for (let i = 0; i < n; i++) m.scratch(OUT + 2 * size * size * step * i, 2);
        return [IN, from, n, parts, scale, OUT, step];
    };
    for (const m of execute(prepare)) {
        for (const [i, slot] of m.slots.entries()) {
            const block = m.read(OUT + 2 * size * size * step * i, size * size, 16);
            for (const [k, [u, v]] of ZIGZAG.entries()) if (k && u < size && v < size) yield [block[size * u + v], SignExt(8, slot[127 - k])];
        }
    }
});

/** F.2.2.1, EXTEND: what so many bits mean */
const meaningOf = (bits, size) => bits >> size - 1 ? bits : bits - 2 ** size + 1;

// What few_steps() knows about the next bits for 2 x 2 samples: what a code and its value stand for, together with all that
// follows. The numbers of the data are inverted. In an entry, coefficients 2, 1 and 4 of the file have 16 bits each above
// the lowest ones.
const FEW_PLACES = { 1: 32, 2: 16, 4: 48 };

proof("JPEG", [...pairs(range(0, 4), [1, 2, 5, 8]), [0, 12]], function* jpeg_few(execute, state, left) {
    const symbols = pairs([0, 1, 2, 3, 4, 15], range(0, Math.min(left + 1, 11))), lengths = left === 12 ? [2] : left === 8 ? [1, 4] : range(1, left + 1);
    const TAILS = IN, all = 63 - 12 + left; // The word is zero after so many bits, together with those in front of these.
    for (const [[run, size], length] of pairs(left === 12 ? [[0, 1], [1, 3]] : symbols, lengths)) {
        const rest = left - length, tail = rest - size, index = state + 1 + run, isPart = size > 0 && index < 4 && tail > 0;
        const start = TAILS + 8 * ((run << 12) + 2 ** Math.max(tail, 0));
        const prepare = m => {
            m.tails = isPart ? samples(m, "tail", start, 2 ** tail, 64) : [];
            return [OUT, TAILS, 16 * run + size, state, length, left];
        };
        for (const m of execute(prepare)) {
            for (const [i, entry] of m.read(OUT, 2 ** rest, 64).entries()) {
                if (size === 0 || index > 4) yield [entry, all];
                else if (tail < 0) yield [entry, 0];
                else {
                    const value = meaningOf(~(i >> tail) & 2 ** size - 1, size), place = FEW_PLACES[index];
                    const own = (place ? BigInt.asUintN(16, BigInt(value)) << BigInt(place) : 0n) + BigInt(index === 4 ? all : (index - state) * 4096 + length + size);
                    yield [entry, isPart ? m.tails[i % 2 ** tail].add(own) : own];
                }
            }
        }
    }
});

// The lanes have tables for blocks of any size. An entry is a step with 32 bits. If `wide`, a step has 64 bits, and in front of
// it are the values of the next eight coefficients, the first one in the highest byte.
proof("JPEG", pairs([1, 2, 4, 16], [0, 1]), function* jpeg_filled(execute, n, wide) {
    const prepare = m => {
        [m.values, m.step] = samples(m, "x", ABOVE, 2, 64);
        return [OUT, n, ABOVE, wide];
    };
    for (const m of execute(prepare)) {
        if (wide) yield* m.read(OUT, 2 * n, 64).map((x, i) => [x, i % 2 ? m.step : m.values]);
        else yield* m.read(OUT, n, 32).map(x => [x, Extract(31, 0, m.step)]);
    }
});

// The same behind a code that passes some coefficients. An entry passes at most 21. So where that gets too much, or if a value
// has no place, only the first step remains. The halves of a step with 64 bits don't change each other.
proof("JPEG", [[4, 8, 1], [4, 8, 3], [2, 5, 4], [2, 3, 5], [2, 8, 8], [1, 8, 16], [20, 8, 1], [20, 8, 2], [21, 8, 3], [16, 3, 9], [15, 0, 16]].flatMap(x => [[...x, 0], [...x, 1]]),
    function* jpeg_steps(execute, most, reach, passed, wide) {
        for (const n of most + passed > 21 ? [1, 2] : wide ? [1, 2, 8] : [1, 2, 4, 16]) {
            const prepare = m => {
                m.byte = passed <= 8 ? m.unknown("value", 8) : byte(0);
                const value = ZeroExt(56, m.byte).shl(Math.max(8 * (8 - passed), 0));
                m.first = m.unknown("first", 64);
                m.write(ABOVE, [value, m.first], 64);
                m.steps = many(n, i => m.unknown(`e${i}`, wide ? 64 : 32));
                m.passed = m.steps.map(e => wide ? e.and(127) : LShR(e, 8).and(127));
                m.values = many(n, i => many(8, b => b < 8 - reach ? byte(0) : m.unknown(`v${i}_${b}`, 8)));
                m.write(IN, m.steps.flatMap((e, i) => wide ? [Concat(m.values[i].toReversed()), e] : [e]), wide ? 64 : 32);
                m.assumed = m.passed.map(x => ULE(x, most));
                return [OUT, IN, n, most, reach, passed, ABOVE, wide];
            };
            for (const m of execute(prepare)) {
                const out = m.read(OUT, n << wide, wide ? 64 : 32);
                for (let i = 0; i < n; i++) {
                    const values = m.values[i], both = (wide ? [[63, 32], [31, 0]] : [[31, 0]]).map(ends => Extract(...ends, m.first).add(Extract(...ends, m.steps[i])));
                    const isAlone = Or(UGT(m.passed[i], 21 - passed), ...wide ? values.slice(0, passed).map(x => x.ne(0)) : []);
                    yield [out[i << wide | wide], wide ? If(isAlone, m.first, Concat(both)) : If(isAlone, Extract(31, 0, m.first), both[0])];
                    if (wide) yield [out[2 * i], Concat(many(8, b => b === 8 - passed ? m.byte : b + passed < 8 ? If(isAlone, byte(0), values[b + passed]) : byte(0)).reverse())];
                }
            }
        }
    });

// B.1.1.5: data goes on up to a marker, which starts with 0xff. The code has the bytes in reverse order.
proof("JPEG", [[]], function* jpeg_bytes(execute) {
    const prepare = m => {
        m.bytes = samples(m, "x", IN, 16);
        return [OUT, IN];
    };
    for (const m of execute(prepare)) {
        yield* zip(m.read(OUT, 16), m.bytes.toReversed());
        yield [m.returned, m.bytes.reduceRight((found, x, i) => If(x.eq(255), word(i + 1), found), word(0))];
    }
});

// The same for the lanes, which take 64 bytes at once and have all bits inverted. What is behind 0xff decides whether that is data.
proof("JPEG", [[]], function* jpeg_fetched(execute) {
    const prepare = m => {
        m.bytes = samples(m, "x", IN, 64);
        return [OUT, IN];
    };
    for (const m of execute(prepare)) {
        yield* zip(m.read(OUT, 64), m.bytes.toReversed().map(x => x.not()));
        yield [m.returned, m.bytes.reduceRight((found, x, i) => If(x.eq(255), word(i), found), word(64))];
    }
});

proof("JPEG", [[]], function* jpeg_odd(execute) {
    const prepare = m => {
        m.numbers = samples(m, "x", IN, 16, 64);
        return [IN];
    };
    for (const m of execute(prepare)) yield [whole(low16(m.returned)), whole(bitsOf(m.numbers.map(x => Extract(15, 15, x).eq(0))))];
});

// A value that is in no table. Its size is at its place in the slot, or up to eight bytes further. If it needs more than eight
// bits, the start of the slot has a list: how many there are, then up to seven coefficients, and the upper bits of each.
proof("JPEG", [...range(1, 16).map(size => [size, 0, 0, 100 - size, size % 8]), [3, 5, 0, 70, 1], [11, 8, 2, 64, 6], [10, 0, 1, 90, 7], [15, 0, 6, 126, 3], [9, 0, 7, 80, 2], [12, 0, 8, 80, 5], [11, 0, 0, 63, 1], [11, 3, 1, 57, 4], [6, 3, 1, 50, 4]],
    function* jpeg_value(execute, size, distance, large, left, bit) {
        const block = size % 5, slot = 128 * (2 + block), at = slot + 1 + left, item = 8 * (1 + block), place = 800 + bit;
        const prepare = m => {
            m.slot = samples(m, "s", IN + slot, 128);
            // Before there is a list, a bit in the number of the block says so.
            const header = large ? { 0: byte(large) } : {}, found = distance ? Object.fromEntries(range(0, distance + 1).map(i => [left + 1 + i, byte(i === distance ? size : 0)]))
                : { [left + 1]: Concat(m.unknown("other", 4), BitVecVal(size, 4)) };
            for (const [i, x] of Object.entries({ ...header, ...found })) m.slot[i] = x;
            m.write(IN + slot, m.slot);
            m.number = Concat(m.unknown("upper", 48), BitVecVal(large ? 0 : 1, 1), m.unknown("lower", 15));
            m.write(ABOVE + item, [m.number], 64);
            m.data = samples(m, "d", m.module.variables.get("lane_bytes").start, 160);
            ["lane_slots", "lane_lists", "lanes", "lane_to"].forEach(name => leave(m, name));
            return [IN, ABOVE, 2, place, block, left, 64];
        };
        for (const m of execute(prepare)) {
            // The data is inverted, and goes from high bits to low ones.
            const bits = many(size, i => place + size + 55 - i).map(i => Extract(i % 8, i % 8, m.data[i >> 3]).not()), raw = ZeroExt(32 - size, size > 1 ? Concat(bits) : bits[0]);
            const value = If(raw.lt(2 ** (size - 1)), raw.sub(2 ** size - 1), raw);
            // Nobody needs the values behind the last coefficient that matters. Their sizes only have to be gone where a value can be.
            const isLarge = left < 64 ? BoolVal(false) : Not(within(value, -128, 127)), isFar = distance && left + 8 < 64;
            const slotNow = [...m.slot], put = (i, x) => slotNow[i] = If(isLarge, x, slotNow[i]);
            if (distance && !isFar) slotNow[left + 1 + distance] = byte(0);
            if (!isFar) slotNow[left + 1] = low8(value);
            put(0, byte(large + 1));
            if (large < 7) {
                put(1 + large, byte(126 - left));
                put(8 + large, Extract(15, 8, value));
            }
            yield* zip(m.read(IN + slot, 128), slotNow);
            yield [m.read(ABOVE + item, 1, 64)[0], If(isLarge, m.number.and(~(1n << 15n)), m.number)];
        }
    });

// Annex C: the codes of a table with the same length follow each other, and those with one bit more begin behind them. So a code
// is in front of the first limit that is larger than it. `limits` has them for 1 to 16 bits, as if all codes had 16.
proof("JPEG", [[]], function* jpeg_code_length(execute) {
    const prepare = m => {
        m.limits = samples(m, "limit", IN, 16, 16);
        m.next = m.unknown("next", 16);
        m.assumed = range(1, 16).map(i => ULE(m.limits[i - 1], m.limits[i]));
        return [IN, ZeroExt(16, m.next)];
    };
    for (const m of execute(prepare)) yield [m.returned, m.limits.reduceRight((found, limit, i) => If(ULT(m.next, limit), word(i + 1), found), word(17))];
});

// F.2.2.1: a first coefficient changes by what follows its code. The lanes add these numbers up while they pass blocks. In the
// lists, bits 16 to 31 of a number have the sum in front of its block, and those from bit 45 on tell where it starts: the data
// goes from its end to the start of the memory, and is inverted. A change of -32768 isn't true: its code is in no table, so it
// is read again. `strange`: the blocks with those. There can be some behind the last one, too, which don't matter. Next to
// them, the other changes are odd, so that it's known which ones the code finds.
// Nothing changes without any code of the table, or if a code has a size above 11, which doesn't exist (table F.1).
const DATA_ROOM = 65536, CODES = [[2, 0b00, 0], [3, 0b010, 5], [3, 0b011, 1], [9, 0b100000000, 11], [16, 0b1000000010000000, 7], [16, 0b1000000010000001, 12]];
proof("JPEG", [[1, []], [8, []], [13, []], [3, [1, 5]], [9, [8]]], relies("jpeg-lanes.h", "DATA_ROOM = 1 << 16,"), relies("jpeg-steps.h", "AHEAD = 55,"), function* jpeg_changes(execute, n, strange) {
    const all = upTo(n, 8) + n + 8, starts = many(all, i => 100 + 37 * i);
    const prepare = m => {
        const isOdd = strange.length > 0;
        m.changes = many(all - 1, i => strange.includes(i) ? BitVecVal(0x8000, 16) : isOdd ? Concat(m.unknown(`change${i}`, 15), BitVecVal(1, 1)) : m.unknown(`change${i}`, 16));
        m.assumed = isOdd ? [] : m.changes.map(x => x.ne(0x8000));
        const first = m.unknown("first", 16), sums = many(all, i => m.changes.slice(0, i).reduce((sum, x) => sum.add(x), first));
        const placeOf = start => DATA_ROOM * 8 - 1 - 55 - start;
        m.write(ABOVE, sums.map((sum, i) => Concat(BitVecVal(placeOf(starts[i]), 19), m.unknown(`room${i}`, 13), sum, m.unknown(`kind${i}`, 3), BitVecVal(i % 6, 6), m.unknown(`left${i}`, 7))), 64);
        const counts = many(16, i => CODES.filter(([bits]) => bits === i + 1).length);
        m.write(IN, counts.map(byte));
        m.write(IN + 16, many(16, i => byte(CODES[i]?.[2] ?? 0)));
        const data = m.module.variables.get("lane_bytes").start + DATA_ROOM, last = Math.ceil(starts.at(-1) / 8) + 10;
        m.data = samples(m, "d", data - last, last).reverse();
        ["both_codes", "lane_part", "lanes", "lane_codes", "lane_lists"].forEach(name => leave(m, name));
        m.scratch(OUT + 2 * n, 2 * upTo(n, 8));
        return [ABOVE, n, IN, IN + 16, OUT];
    };
    for (const m of execute(prepare)) {
        for (const [i, change] of m.read(OUT, n, 16).entries()) {
            if (!strange.includes(i)) {
                yield [change, m.changes[i]];
                continue;
            }
            const bitsAt = (at, count) => Concat(many(count, k => starts[i] + at + k).map(k => Extract(7 - k % 8, 7 - k % 8, m.data[k >> 3]).not()));
            yield [change, CODES.filter(([, , size]) => size <= 11).reduce((others, [length, code, size]) => {
                const extra = size ? ZeroExt(16 - size, bitsAt(length, size)) : BitVecVal(0, 16);
                return If(bitsAt(0, length).eq(code), size ? If(ULT(extra, 1 << size - 1), extra.sub((1 << size) - 1), extra) : BitVecVal(0, 16), others);
            }, BitVecVal(0, 16))];
        }
    }
});

/** JFIF 1.02, "Conversion to and from RGB": brightness, and both differences to it. The colors are lists of factors and
 * terms. */
function differencesOf(b, g, r) {
    const [red, green, blue] = [299, 587, 114].map(x => Fraction.of(x, 1000)), one = Fraction.of(1);
    const moreBlue = one.div(one.sub(blue).mul(2)), moreRed = one.div(one.sub(red).mul(2));
    return [
        [blue, green, red, 0],
        [one.sub(blue).mul(moreBlue), green.neg().mul(moreBlue), red.neg().mul(moreBlue), 128],
        [blue.neg().mul(moreRed), green.neg().mul(moreRed), one.sub(red).mul(moreRed), 128],
    ].map(([b1, g1, r1, start]) => new Real([[b1, b], [g1, g], [r1, r]].flatMap(([factor, color]) => color.map(([x, term]) => [factor.mul(x), term])), start));
}

// All samples of 16 n pixels, and whether these are opaque
proof("MAKE_JPEG", [[1], [2], [3]], function* jpeg_samples(execute, n) {
    const prepare = m => {
        m.pixels = samples(m, "p", IN, 64 * n);
        return [IN, n, OUT, ABOVE, MORE];
    };
    for (const m of execute(prepare)) {
        yield [m.returned, oneIf(And(every(m.pixels, 3, 4).map(x => x.eq(255))))];
        const planes = [OUT, ABOVE, MORE].map(start => m.read(start, 16 * n));
        for (let i = 0; i < 16 * n; i++) {
            const exact = differencesOf(...m.pixels.slice(4 * i, 4 * i + 3).map(x => [[1, whole(x)]]));
            for (const [k, plane] of planes.entries()) yield new Near(plane[i], exact[k], 0.5134);
        }
    }
});

// The same for two rows. Colors are those of the mean of 2 x 2 pixels. If a pixel isn't opaque, nobody uses the samples.
proof("MAKE_JPEG", [[1, "opaque"], [2, "opaque"], [1, "any"], [2, "any"]], function* jpeg_halves(execute, n, alphas) {
    const stride = 64 * n + 16, yStride = 16 * n + 16;
    const prepare = m => {
        m.rows = many(2, y => samples(m, `p${y}_`, IN + y * stride, 64 * n));
        if (alphas === "opaque") {
            m.rows = m.rows.map(row => row.map((x, i) => i % 4 === 3 ? byte(255) : x));
            m.rows.forEach((row, y) => m.write(IN + y * stride, row));
        } else {
            for (const [start, size] of [[OUT, 16 * n], [OUT + yStride, 16 * n], [ABOVE, 8 * n], [MORE, 8 * n]]) m.scratch(start, size);
        }
        return [IN, stride, n, OUT, yStride, ABOVE, MORE];
    };
    for (const m of execute(prepare)) {
        yield [m.returned, oneIf(And(m.rows.flatMap(row => every(row, 3, 4)).map(x => x.eq(255))))];
        if (alphas === "any") continue;
        // 16 x 2 pixels of a color that is known already, which is white at first, get its samples. The brightness of both rows is that of
        // the upper one.
        const part = (rows, at) => rows.map(row => row.slice(64 * at, 64 * at + 64)), white = many(2, () => many(64, () => byte(255)));
        let bright = m.rows;
        for (let k = 0; k < n; k++) {
            const now = part(m.rows, k), upper = k ? part(bright, k - 1)[0] : null;
            const known = [[white, white], ...k ? [[part(m.rows, k - 1), [upper, upper]]] : []].find(both => both.every(rows => areSame(m, now.flat(), rows.flat())));
            if (!known) continue;
            for (const rows of known) yield* zip(now.flat(), rows.flat());
            [m.rows, bright] = zip([m.rows, bright], known).map(([all, rows]) => all.map((row, y) => row.toSpliced(64 * k, 64, ...rows[y])));
        }
        for (const [y, row] of bright.entries()) {
            for (const [i, result] of m.read(OUT + y * yStride, 16 * n).entries()) {
                yield new Near(result, differencesOf(...row.slice(4 * i, 4 * i + 3).map(x => [[1, whole(x)]]))[0], 0.5075);
            }
        }
        const planes = [ABOVE, MORE].map(start => m.read(start, 8 * n));
        for (let i = 0; i < 8 * n; i++) {
            const four = m.rows.flatMap(x => [0, 1].map(k => x.slice(4 * (2 * i + k)))), exact = differencesOf(...many(3, c => four.map(x => [0.25, whole(x[c])])));
            for (const [k, plane] of planes.entries()) yield new Near(plane[i], exact[k + 1], 0.5075);
        }
    }
});

// The nearest colors to those in front of white
proof("MAKE_JPEG", [1, 2, 3, 4, 5, 8, 9, 17].map(n => [n]), function* jpeg_white(execute, n) {
    const prepare = m => {
        m.pixels = samples(m, "p", IN, 4 * n);
        return [IN, n];
    };
    for (const m of execute(prepare)) {
        const out = m.read(IN, 4 * n);
        for (const i of range(0, 4 * n, 4)) {
            const alpha = whole(m.pixels[i + 3]);
            for (let c = 0; c < 3; c++) {
                const rest = whole(out[i + c]).mul(255).sub(whole(m.pixels[i + c]).mul(alpha)).sub(word(255).sub(alpha).mul(255));
                yield within(rest, -127, 127);
            }
            yield [out[i + 3], 255];
        }
    }
});

// T.81, figure A.6: pairs of u and v
const ZIGZAG = range(0, 15).flatMap(sum => range(0, 8).map(i => sum % 2 ? [sum - i, i] : [i, sum - i]).filter(at => at.every(x => 0 <= x && x < 8)));
const WAVE_STEPS = { finest: () => 1, coarsest: () => 255, mixed: (u, v) => 2 + 3 * u + 5 * v };

// T.81, A.3.3: the strengths of 64 waves, which the writer has these factors larger
const jpegWave = (k, i) => k ? cosine((2 * i + 1) * k, 16).div(2) : root(Fraction.of(1, 8));
function* strengthsAreNear(strengths, samples) {
    const places = pairs(range(0, 8), range(0, 8));
    for (const [i, [u, v]] of places.entries()) {
        const size = Fraction.of(ACROSS[u]).mul(Fraction.of(DOWN[v]));
        const exact = new Real(places.map(([x, y]) => [jpegWave(u, x).mul(jpegWave(v, y)).mul(size), whole(samples[y][x])]), i ? 0 : Fraction.of(-1024).mul(size));
        yield new Near(strengths[i], exact, size.mul(Fraction.of(strengthError(u, v) - 1e-6)), { low: -32768, high: 32767 });
    }
}
const jpegSquare = (m, stride) => many(8, y => samples(m, `s${y}_`, IN + stride * y, 8));
proof("MAKE_JPEG", [[]], function* jpeg_strengths(execute) {
    const stride = 24, prepare = m => {
        m.samples = jpegSquare(m, stride);
        return [IN, stride, OUT];
    };
    for (const m of execute(prepare)) yield* strengthsAreNear(m.read(OUT, 64, 16), m.samples);
});

// The same for what is behind white and black: eight times the values, from -128 to 127. The strengths are those of the values.
proof("MAKE_JPEG", [[]], function* jpeg_behind(execute) {
    const places = pairs(range(0, 8), range(0, 8));
    const prepare = m => {
        m.values = samples(m, "v", IN, 64, 16, { used: 8 });
        return [IN, OUT];
    };
    for (const m of execute(prepare)) {
        const strengths = m.read(OUT, 64, 16);
        for (const [i, [u, v]] of places.entries()) {
            const size = Fraction.of(ACROSS[u]).mul(Fraction.of(DOWN[v]));
            const exact = new Real(places.map(([x, y]) => [jpegWave(u, x).mul(jpegWave(v, y)).mul(size).div(8), signed(m.values[8 * y + x])]));
            yield new Near(strengths[i], exact, size.mul(Fraction.of(strengthError(u, v) - 1e-6)).div(8).add(Fraction.of(1, 2)), { low: -32768, high: 32767 });
        }
    }
});

// T.81, A.3.3, back from waves to eight times the values, in one direction. Two of them follow each other, and eight waves of the
// size 1 have a sum of at most 2.65. So values are at most (2.65 + 1) * 1.6 / 8 = 0.73 off. What counts as behind white is above
// 127.5 there, and so what is left of the sample is at least 126.77. A decoder shows white from 126.5 on. It's the same for black.
//
// Numbers from -16384 to 16383 are enough. Samples and what is behind them are at most 143, and a level is off by at most 0.65
// steps, or 140. After the first direction, that is at most 8 * (143 * 2.83 + 140 * 2.65) = 6206.
proof("MAKE_JPEG", [[]], function* jpeg_values(execute) {
    const prepare = m => {
        m.waves = samples(m, "w", IN, 64, 16, { used: 15 });
        return [IN, OUT];
    };
    for (const m of execute(prepare)) {
        for (const [i, value] of m.read(OUT, 64, 16).entries()) {
            const exact = new Real(range(0, 8).map(k => [jpegWave(k, i >> 3), signed(m.waves[8 * k + i % 8])]));
            yield new Near(value, exact, 1.6, { low: -32768, high: 32767 });
        }
    }
});

// What native/proofs/Spec/JpegChecked.lean says about square_stays(), one step after the other. All numbers have 32 bits, and those that
// have 16 in the code go through these.
const wrapped = x => signed(low16(x)), saturated = x => wrapped(limited(x, -32768, 32767));
const jpegPlace = k => 8 * ZIGZAG[k][0] + ZIGZAG[k][1];
export const JPEG_PLACES = range(0, 64).map(jpegPlace);
/** Eight times the waves of the file, in the order of the transform */
export function jpegFile(levels, kept, eights) {
    const some = ZIGZAG.map((_, k) => k ? kept[jpegPlace(k)].lt(0) : BoolVal(false)), all = [];
    for (const [k] of ZIGZAG.entries()) {
        const at = jpegPlace(k), stays = k ? And(some[k], Or(kept[at].lt(-1), ...[-2, -1, 1, 2].filter(by => k + by in some).map(by => some[k + by]))) : BoolVal(true);
        all[at] = wrapped(If(stays, levels[at].mul(eights[at]), 0));
    }
    return all;
}
// cos(k * (2 * i + 1) * pi / 16) / 2 in 32768 parts
const JPEG_BACK = [[11585, 11585, 11585, 11585, 11585, 11585, 11585, 11585], [16069, 13623, 9102, 3196, -3196, -9102, -13623, -16069], [15137, 6270, -6270, -15137, -15137, -6270, 6270, 15137],
    [13623, -3196, -16069, -9102, 9102, 16069, 3196, -13623], [11585, -11585, -11585, 11585, 11585, -11585, -11585, 11585], [9102, -16069, 3196, 13623, -13623, -3196, 16069, -9102],
    [6270, -15137, 15137, -6270, -6270, 15137, -15137, 6270], [3196, -9102, 13623, -16069, 16069, -13623, 9102, -3196]];
export const jpegBack = x => range(0, 8).map(i => extended(clamp(Sum(x.map((wave, k) => wave.mul(JPEG_BACK[k][i]))).add(16384).shr(15), 16, true), 32, true));
export const jpegBehind = value => wrapped(limited(value.sub(1020), 0, 120).or(limited(value.add(1028), -120, 0)));
const jpegWaves = (strengths, scales) => zip(strengths, scales).map(([x, scale]) => jpegProduct(x, scale));
/** The size of a number that has 16 bits in the code */
const jpegSize = x => whole(absolute(lowest(x, 16)));
/** By how much more than its half a wave is off, and what it loses. These are the instructions of the code, so that both have the same terms. */
const jpegOver = (wave, off, half) => LANES.sub_sat_u(lowest(off, 16), LANES.min_u(LANES.abs(lowest(wave, 16)), lowest(half, 16)));
const jpegLost = over => over.map(x => extended(LANES.min_u(x, BitVecVal(4095, 16)), 32, true));
const jpegSum = lost => Sum(lost.map(x => x.mul(x)));
/** One of two numbers with 16 bits, for each byte, as a mask chooses in the code */
const byMask = (condition, a, b) => Concat([1, 0].map(i => If(condition, ...[a, b].map(x => Extract(8 * i + 7, 8 * i, x)))));
/** The first look, and the values on its way. These numbers have 16 bits. */
export function jpegFirst({ levels, kept, strengths, scales, eights, halves, rest, mean }) {
    const waves = jpegWaves(strengths, scales), zero = BitVecVal(0, 16), file = zip(levels, eights).map(([x, eight]) => LANES.mul(lowest(x, 16), lowest(eight, 16)).shl(1));
    // Without the level, or without both if it's a weak one, as the code finds it
    const most = waves.map((x, k) => {
        const [wave, now] = [x, kept[k]].map(x => lowest(x, 16)), size = LANES.abs(LANES.sub_sat_s(k ? byMask(now.eq(0), zero, file[k]) : file[k], wave));
        return LANES.max_u(size, byMask(now.eq(-1), LANES.abs(wave), zero));
    });
    const over = waves.map((wave, k) => jpegOver(wave, most[k], halves[k])), lost = jpegLost(over), sum = jpegSum(lost);
    return { waves, over, lost, sum, right: And(sum.le(rest), magnitude(signed(LANES.sub_sat_s(file[0], lowest(waves[0], 16)))).le(mean)) };
}
/** The second one */
export function jpegSecond({ strengths, scales, halves, rest, mean, waves: file, first, behind }) {
    const waves = jpegWaves(strengths, scales), parts = jpegWaves(behind, scales), off = zip(file, waves).map(([x, wave]) => LANES.sub_sat_s(lowest(x, 16).shl(1), lowest(wave, 16)));
    const both = [off, zip(off, parts).map(([x, part]) => LANES.sub_sat_s(x, lowest(part, 16)))], over = both.map(list => waves.map((wave, k) => jpegOver(wave, LANES.abs(list[k]), halves[k]))), [lost, other] = over.map(jpegLost);
    const sums = [lost, other].map(jpegSum), mostly = signed(off[0]), now = mostly.sub(parts[0]);
    const right = And(And(first.map(x => magnitude(x).le(16383))), sums[1].le(rest), Or(magnitude(now).le(mean), And(sums[0].le(rest), Or(magnitude(mostly).le(mean), And(mostly.lt(0), now.ge(0)), And(mostly.ge(0), now.lt(0))))));
    return { waves, parts, over, lost, other, sums, right };
}

/** Any numbers with as many bits instead of these, as a cut. The code has those that it calculates with 32 bits in this form. */
const anything = list => list.map(term => ({ term, low: 0, high: 2 ** term.size - 1 })), wider = x => extended(x, 32, true);
proof("MAKE_JPEG", [[]], function* jpeg_way(execute) {
    const prepare = m => {
        [m.levels, m.kept] = [samples(m, "level", IN, 64, 16), samples(m, "kept", IN + 0x80, 64, 16)];
        m.division = anyDivision(m, ABOVE);
        return [IN, IN + 0x80, ABOVE, OUT];
    };
    for (const m of execute(prepare)) {
        const [file, first, behind] = range(0, 3).map(i => m.read(OUT + 128 * i, 64, 16));
        yield* jpegFile(m.levels.map(signed), m.kept.map(signed), m.division.eights).map((x, i) => [file[i], low16(x)]);
        // The first direction is for each wave down, and the other one for each place across.
        const down = i => range(0, 8).map(u => file[8 * u + i % 8]), across = i => range(0, 8).map(v => first[8 * (i % 8) + v]);
        yield* range(0, 64).map(i => [first[i], low16(jpegBack(down(i).map(signed))[i >> 3]), [anything(down(i))]]);
        const values = range(0, 64).map(i => jpegBack(across(i).map(wider))[i >> 3]);
        yield* values.map((x, i) => [behind[i], low16(jpegBehind(x)), [anything(across(i).map(wider)), anything([x])]]);
    }
});

const times15 = (a, b) => a * b / 32768, sumOf = list => list.reduce((a, b) => a + b, 0);
/** What square_stays() finds out about a square, nearly: the sums of what it loses at first, with the levels of the file, and without what is
 * behind white and black. Then the mean with that and without it. */
function nearlyLost({ level, kept, strength, eight, scale, half }) {
    const all = range(0, 64), waves = all.map(k => times15(strength[k], scale[k])), lost = list => sumOf(list.map((x, k) => Math.min(4095, Math.max(0, Math.abs(x) - Math.min(Math.abs(waves[k]), half))) ** 2));
    const some = ZIGZAG.map((_, k) => k > 0 && kept[jpegPlace(k)] < 0), file = many(64, () => 0), first = all.map(k => (k && !kept[k] ? 0 : 2 * level[k] * eight) - waves[k]);
    for (const k of all) if (!k || some[k] && (kept[jpegPlace(k)] < -1 || [-2, -1, 1, 2].some(by => some[k + by]))) file[jpegPlace(k)] = level[jpegPlace(k)] * eight;
    const turned = (x, back) => all.map(i => sumOf(all.map(k => times15(times15(x[k], JPEG_BACK[back ? k >> 3 : i >> 3][back ? i >> 3 : k >> 3]), JPEG_BACK[back ? k & 7 : i & 7][back ? i & 7 : k & 7]))));
    const behind = turned(turned(file, true).map(x => limited0(x - 1020, 0, 120) + limited0(x + 1028, -120, 0)), false), off = file.map((x, k) => 2 * x - waves[k]), other = off.map((x, k) => x - 2 * behind[k]);
    return { sums: [lost(first.map((x, k) => kept[k] === -1 ? Math.max(Math.abs(x), Math.abs(waves[k])) : x)), lost(off), lost(other)], means: [off[0], other[0]] };
}
const limited0 = (x, low, high) => Math.max(low, Math.min(high, x));

/** Squares for each way through square_stays(). Many have values behind white or black. How much they may lose is chosen last: between two of the
 * sums, or more or less than all of them, and the same for the mean. */
function someStrengths() {
    const step = random.one([8, 30, 60]), sign = random.one([-1, 1]), rare = random.often(20), flat = rare || random.often(50), wild = !rare && random.often(10);
    const level = many(64, () => 0), kept = many(64, () => 0), scale = [], strength = [], half = rare ? 1 : random.one([1, 8 * step]), off = rare ? random.between(600, 2200) : random.one([0, 0, random.between(-200, 2200)]);
    level[0] = sign * Math.round((flat ? random.between(1030, 1160) : random.between(400, 900)) / step);
    if (!flat) level[random.one([1, 8])] = Math.round(random.between(300, 700) / step);
    // Weak levels, which could be left out
    for (const k of range(3, 3 + random.one(rare ? [1, 8] : [0, 8, 16]))) level[jpegPlace(k)] = random.one([-1, 1]);
    for (const [k, [v, u]] of pairs(range(0, 8), range(0, 8)).entries()) {
        const size = ACROSS[u] * DOWN[v];
        kept[k] = level[k] ? Math.abs(level[k]) > 1 ? -2 : -1 : 0;
        // The writer has no such number, but then the first sum can be the smallest one.
        if (level[k] && (rare ? k === jpegPlace(3) : random.often(4))) kept[k] = 1;
        strength.push(limited0(Math.round((step * level[k] - (k ? 0 : sign * off / 16)) * size), -32768, 32767));
        scale.push(Math.floor(524288 / size));
        if (wild) level[k] = random.between(-32768, 32767);
    }
    const { sums, means } = nearlyLost({ level, kept, strength, eight: 8 * step, scale, half });
    const between = list => { const all = [0, ...list.map(Math.abs).sort((a, b) => a - b)], i = random.one(range(0, all.length)); return Math.min(2 ** 31 - 1, Math.floor(i + 1 < all.length ? (all[i] + all[i + 1]) / 2 : 2 * all[i] + 100)); };
    return Object.fromEntries([
        ["rest", between(sums)], ["mean", between(means)],
        ...range(0, 64).flatMap(k => [[`level${k}`, level[k] & 0xffff], [`kept${k}`, kept[k] & 3], [`strength${k}`, strength[k] & 0xffff], [`eight${k}_`, 8 * step], [`scale${k}_`, scale[k]], [`half${k}_`, half]]),
    ]);
}

// The writer has 0, -1 or -2 in `kept`: yes_is_right in native/proofs/Spec/JpegStays.lean needs that, and Division.leftOut there has only these.
proof("MAKE_JPEG", inParts(12, [[]]), function* jpeg_stays(execute) {
    const levels = 0, kept = 0x80, strengths = 0x100;
    const prepare = m => {
        m.levels = samples(m, "level", IN + levels, 64, 16);
        m.kept = many(64, k => SignExt(14, m.unknown(`kept${k}`, 2)));
        m.write(IN + kept, m.kept, 16);
        m.strengths = samples(m, "strength", IN + strengths, 64, 16);
        m.division = anyDivision(m, ABOVE);
        m.choose = someStrengths;
        return [IN + levels, IN + kept, IN + strengths, ABOVE, OUT];
    };
    for (const m of execute(prepare)) {
        const way = m.read(OUT, 256, 16), [file, first, behind, parts] = range(0, 4).map(i => way.slice(64 * i, 64 * i + 64));
        const inputs = { ...m.division, levels: m.levels.map(signed), kept: m.kept.map(signed), strengths: m.strengths.map(signed) };
        // jpeg_way and jpeg_behind are about these.
        yield* asCalculated(m, "way", way);
        const one = jpegFirst(inputs), two = jpegSecond({ ...inputs, waves: file.map(signed), first: first.map(signed), behind: parts.map(signed) });
        yield [m.returned, oneIf(Or(one.right, two.right)), [
            // Keep the 16-bit lanes before sign extension. In particular, subtracting the two DC
            // values below needs their signs after the cut just as it does in square_stays().
            // The first test and the file always use the same mean. The last test may reuse
            // the failure of the first one, so keep the file's DC coefficient throughout.
            anything(first), anything(file.slice(1)), anything(behind), anything(parts),
            anything([...one.over, ...two.over.flat()]), anything([one.sum, ...two.sums]), anything([one.waves[0], two.parts[0]].map(low16)),
        ].map(group => group.map(cut => ({ ...cut, local: true })))];
    }
});

/** Numbers for the tables of anyDivision that fit together as in the writer: each wave has this step. The values of a square with
 * wild ones are too large. mean and rest: how much it may lose */
function someDivision({ step, wild = false, mean, rest, half = 8 * step }) {
    const table = (name, value) => pairs(range(0, 8), range(0, 8)).map(([u, v], k) => {
        const size = ACROSS[u] * DOWN[v] * step, more = Math.min(Math.floor(Math.log2(size * 32767.5 / 32768)), 14);
        return [`${name}${k}_`, Math.floor(value(size, 2 ** more))];
    });
    return Object.fromEntries([
        ...table("factor", (size, unit) => 32768 * unit / size), ...table("shift", (_, unit) => 32768 / unit), ...table("none", (_, unit) => 0.55 * unit), ...table("weak", (_, unit) => 0.67 * unit),
        ...table("eight", () => wild ? random.between(0, 32767) : 8 * step), ...table("scale", size => 524288 * step / size), ...table("half", () => half), ["mean", mean], ["rest", rest],
    ]);
}
// Squares with white or black samples for jpeg_pushed, some for each way through push_behind() and square_stays(): the step, how much the mean and all waves may lose,
// half a step, four colors, the last row of the upper two, and the last column of the left ones
const MOST = 2 ** 31 - 1, EDGES = [
    [60, 0, MOST, 480, [0, 255, 130, 255], 1, 6, { mask0: 0 }], [30, MOST, MOST, 240, [0, 255, 60, 200], 4, 0, { mask0: 0 }],
    [60, MOST, 262144, 60, [130, 60, 255, 60], 7, 6], [1, 0, MOST, 89, [130, 200, 130, 255], 4, 0], [1, MOST, 2097152, 1, [255, 60, 0, 130], 4, 1],
    [1, 0, 4096, 64, [255, 0, 200, 255], 4, 5], [60, 0, 2048, 480, [0, 130, 0, 255], 6, 4], [16, 0, 1, 16, [0, 200, 130, 200], 1, 2],
    [60, 0, 16384, 60, [60, 130, 130, 255], 0, 2], [16, 0, 262144, 16, [255, 255, 200, 60], 0, 0], [60, 64, 2097152, 55, [0, 200, 255, 0], 2, 2],
    [8, 0, 32768, 8, [0, 60, 0, 0], 4, 2], [30, 64, 2048, 190, [0, 0, 255, 255], 6, 3], [16, 0, 1, 128, [0, 130, 130, 0], 2, 2],
    [30, 64, 16384, 56, [255, 255, 0, 0], 0, 5], [16, 64, 1, 171, [255, 0, 0, 60], 4, 0], [30, 128, 131072, 30, [200, 130, 255, 200], 1, 4],
    [8, MOST, 1, 8, [255, 255, 0, 60], 6, 4], [30, 4096, 1, 30, [255, 255, 130, 255], 4, 6], [30, 64, 16384, 131, [60, 0, 0, 0], 7, 6],
    [8, 32, 1, 64, [0, 0, 0, 200], 2, 2], [8, 16, 1, 64, [0, 60, 0, 200], 0, 2], [8, MOST, 256, 64, [60, 0, 130, 130], 1, 5],
    [8, 256, 1, 64, [130, 60, 60, 255], 0, 4], [8, MOST, 512, 64, [0, 255, 0, 0], 0, 0], [30, MOST, 1, 123, [0, 0, 255, 255], 2, 6],
    [8, 0, 1, 64, [0, 0, 130, 60], 1, 7], [30, 0, 1, 240, [255, 255, 255, 130], 0, 4], [8, 8, 1, 155, [0, 255, 0, 255], 2, 1],
    [60, 0, MOST, 480, [0, 255, 200, 130], 7, 1], [60, 0, MOST, 97, [60, 130, 255, 200], 5, 6], [60, 0, MOST, 1, [255, 130, 0, 255], 4, 4],
    [16, 0, 8192, 128, [0, 200, 255, 130], 0, 1], [30, 128, 4194304, 240, [130, 0, 200, 0], 4, 1], [30, 256, MOST, 48, [255, 255, 200, 130], 2, 4],
    [60, 4096, 1, 480, [130, 255, 200, 200], 2, 0], [16, 64, 1, 128, [60, 255, 255, 255], 3, 7], [60, 1024, 1, 480, [200, 130, 255, 60], 1, 7],
    [30, MOST, MOST, 240, [255, 200, 200, 0], 1, 7], [8, 512, MOST, 79, [200, 130, 130, 255], 0, 1], [30, MOST, MOST, 240, [0, 255, 200, 130], 2, 2],
    [8, 0, MOST, 64, [0, 255, 255, 0], 6, 3, { wild: true }], [16, 0, MOST, 64, [0, 255, 255, 0], 0, 3, { wild: true }],
    [8, 0, 1, 64, [0, 255, 255, 0], 1, 3, { wild: true }], [16, 0, 1, 64, [0, 255, 255, 0], 2, 3, { wild: true }],
];
function someEdges() {
    const [step, mean, rest, half, sides, down, across, { mask0 = 1, wild } = {}] = random.one(EDGES);
    return {
        ...someDivision({ step, wild, mean, rest, half }), mask0,
        ...Object.fromEntries(pairs(range(0, 8), range(0, 8)).map(([y, x]) => [`s${y}_${x}`, sides[2 * (y > down) + (x > across)]])),
    };
}

// If push_behind() writes other levels, they are those of some strengths, as in jpeg_written, and square_stays() says yes to them.
proof("MAKE_JPEG", [[]], function* jpeg_pushed(execute) {
    const stride = 24, prepare = m => {
        m.samples = jpegSquare(m, stride);
        m.division = anyDivision(m, ABOVE);
        let attempt = 0;
        m.choose = () => {
            // If the arguments to the two calls differ, also try opposite answers.
            const verdict = attempt++ & 1;
            return { ...someEdges(), stays0: verdict, stays1: 1 - verdict };
        };
        // jpeg_stays proves square_stays separately. Here any answer must work,
        // and the two calls can share it only if all their inputs are identical.
        const calls = [];
        m.replaced.square_stays = (x, kept, strengths, division) => {
            const args = [x, kept, strengths].flatMap(p => m.read(p, 64, 16)).concat(m.read(division, 7 * 64 + 4, 16));
            const same = calls.find(({ inputs }) => inputs.every((v, i) => v === args[i]));
            if (same) return same.answer;
            const answer = ZeroExt(31, m.unknown(`stays${calls.length}`, 1));
            calls.push({ inputs: args, answer });
            return answer;
        };
        [m.levels, m.masks, m.mean] = [samples(m, "level", OUT, 64), samples(m, "mask", MORE, 2, 64), samples(m, "mean", MORE + 0x100, 1, 16)];
        return [IN, stride, ABOVE, OUT, MORE, MORE + 0x100, LAST];
    };
    for (const m of execute(prepare)) {
        const bytes = m.read(OUT, 64), masks = m.read(MORE, 2, 64), [mean] = m.read(MORE + 0x100, 1, 16), before = [...m.levels, ...m.masks, ...m.mean];
        const [large, right] = m.read(LAST + 514, 2, 16);
        // Is this a way where all levels stay?
        m.stays ??= [...bytes, ...masks, mean].every((x, i) => x === before[i]);
        if (!m.stays) {
            yield [large, 0];
            yield [right, 1];
        }
        yield* strengthsAreNear(m.read(LAST, 64, 16), m.samples);
        yield* asCalculated(m, "pushed", m.read(LAST + 128, 64, 16));
        if (m.stays) {
            yield* [...bytes, ...masks, mean].map((x, i) => [x, before[i]]);
            yield* asCalculated(m, "rest", [...m.read(LAST + 256, 64), ...m.read(LAST + 320, 64), ...m.read(LAST + 384, 2, 64), ...m.read(LAST + 400, 112), ...m.read(LAST + 512, 1, 16), large, right]);
            continue;
        }
        yield* areDivided(m, { bytes, masks, mean }, LAST + 256);
        yield* [...m.read(LAST + 320, 64), ...m.read(LAST + 400, 112)].map(x => [x, 0]);
    }
});

// By how much more than its half a wave is off. Half a step of the standard is at most 127.5, and all of these are times 16.
proof("MAKE_JPEG", [[]], function* jpeg_losses(execute) {
    const prepare = m => {
        [m.off, m.waves] = [["o", IN], ["w", IN + 16]].map(([name, address]) => samples(m, name, address, 8, 16));
        // The seven tables of a Division
        m.write(ABOVE, many(6 * 64, () => 0), 16);
        m.halves = samples(m, "h", ABOVE + 6 * 128, 8, 16, { used: 12 });
        m.write(ABOVE + 6 * 128 + 16, many(56, () => 0), 16);
        return [IN, IN + 16, ABOVE, OUT];
    };
    for (const m of execute(prepare)) {
        for (const [i, lost] of m.read(OUT, 8, 16).entries()) {
            const size = magnitude(signed(m.waves[i])), half = signed(m.halves[i]), more = whole(m.off[i]).sub(If(size.lt(half), size, half));
            yield Implies(half.ge(0), whole(lost).eq(limited(more, 0, 4095)));
        }
    }
});

// T.81, A.3.3 and A.3.4: the strengths of 64 waves, divided by their steps. The division has two factors for each of them,
// whose product is the nearest one that 16 bits allow. The code writes how large its waves are, times 32. The first quotients
// decide which levels are left out: small ones, and those that aren't much larger and have only such small ones near them. A bit
// in a mask says whether a level stays or is at least 2, and another one that one is large.
// For each block, is_flat can stop at the first row, find a difference later, or find none. Check the nine pairs separately.
proof("MAKE_JPEG", [[1, "finest"], [1, "coarsest"], [1, "mixed"], ...inParts(9, [[2, "mixed"]])], function* jpeg_levels(execute, n, steps) {
    const stride = 24;
    const wave = (k, i) => k ? cosine((2 * i + 1) * k, 16).div(2) : root(Fraction.of(1, 8)), places = pairs(range(0, 8), range(0, 8));
    const waves = many(8, k => many(8, i => wave(k, i)));
    const prepare = m => {
        m.samples = many(n, i => many(8, y => samples(m, `s${i}_${y}_`, IN + 8 * i + stride * y, 8)));
        const sizes = places.map(([u, v]) => ACROSS[u] * DOWN[v] * WAVE_STEPS[steps](u, v));
        m.more = sizes.map(size => Math.min(Math.floor(Math.log2(Math.floor(32767.5 / 32768 * size))), 14));
        const smallest = more => places.map(([u, v], i) => Math.floor((WAVE_STEPS[steps](u, v) < 3 ? 0.5 : 0.5 + 0.1 * (u + v) / 14 + more) * 2 ** m.more[i]));
        m.none = smallest(0);
        m.weak = smallest(0.12);
        m.write(ABOVE, [...sizes.map((size, i) => Math.round(32768 * 2 ** m.more[i] / size)), ...m.more.map(k => 32768 >> k), ...m.none, ...m.weak], 16);
        return [IN, stride, n, ABOVE, OUT, MORE, MORE + 0x100, LAST];
    };
    for (const m of execute(prepare)) {
        const large = [];
        for (let i = 0; i < n; i++) {
            const strengths = m.read(LAST + 128 * i, 64, 16), levels = m.read(OUT + 64 * i, 64), [mean] = m.read(MORE + 0x100 + 2 * i, 1, 16);
            const first = m.read(LAST + 128 * (n + i), 64, 16), some = [], strong = [];
            const block = m.samples[i].flat(), flat = areSame(m, block, block.map(() => block[0]));
            for (const [k, [u, v]] of ZIGZAG.entries()) {
                const step = WAVE_STEPS[steps](u, v), all = places.map(([x, y]) => [waves[u][x].mul(waves[v][y]).div(step), whole(m.samples[i][y][x])]);
                const exact = new Real(all, k ? 0 : Fraction.of(-1024, step));
                const place = 8 * u + v, times = 2 ** m.more[place], size = magnitude(signed(first[place]));
                yield new Near(strengths[place], exact, 0.7493, { low: -32768, high: 32767 });
                yield new Near(first[place], new Real(all.map(([share, x]) => [share.mul(times), x]), k ? 0 : Fraction.of(-1024 * times, step)), Math.min(0.2493 * times, 10), { low: -32768, high: 32767 });
                some.push(k ? size.gt(m.none[place]) : BoolVal(false));
                strong.push(size.gt(m.weak[place]));
                if (!flat) yield k ? new Near(levels[k], exact, 0.7493, { low: -128, high: 127 }) : new Near(mean, exact, 0.7493, { low: -32768, high: 32767 });
            }
            if (flat) {
                // A block of one color has this mean and no waves. Its levels stay as they were, and nobody looks at them.
                const step = WAVE_STEPS[steps](0, 0), apart = Math.floor(0.7493 * step);
                yield within(signed(mean).mul(step).sub(whole(block[0]).mul(8).sub(1024)), -apart, apart);
                for (const at of [0, 1]) yield [m.read(MORE + 8 * (n * at + i), 1, 64)[0], 0];
                large.push(BoolVal(false));
                continue;
            }
            // What follows is only about the first quotients, whatever they are.
            for (const x of first.map(x => extended(x, 32, true))) yield [x, x];
            const near = k => Or([-2, -1, 1, 2].filter(by => k + by in some).map(by => some[k + by]));
            const stays = some.map((x, k) => And(x, Or(strong[k], near(k))));
            // A file has no code for a level of 0.
            for (const [k, x] of stays.entries()) if (k) yield Implies(x, levels[k].ne(0));
            yield [levels[0], 0];
            const sizes = [word(0)];
            for (const level of levels.slice(1)) {
                yield [level, level]; // What follows is only about these.
                sizes.push(If(level.lt(0), signed(level).neg(), signed(level)));
            }
            for (const [at, all] of [stays, sizes.map(size => size.gt(1))].entries()) {
                const [mask] = m.read(MORE + 8 * (n * at + i), 1, 64);
                yield* all.map((x, k) => [Extract(k, k, mask), If(x, BitVecVal(1, 1), 0)]);
            }
            large.push(Or(sizes.map(size => size.ge(124))));
        }
        yield [m.returned, Sum(large.map((x, i) => oneIf(x).shl(n - 1 - i)))];
    }
});

// What native/proofs/Spec/JpegWritten.lean says about the levels of a file, for any tables of the division. definitions.mjs proves that it's
// the same. All lists have the order of the transform, and the levels and whether they stay that of the file.
const jpegProduct = (a, b) => extended(LANES.q15mulr_sat_s(lowest(a, 16), lowest(b, 16)), 32, true);
export function jpegWritten({ strengths, factors, shifts, nones, weaks }) {
    const quotients = zip(strengths, factors).map(([a, b]) => jpegProduct(a, b)), sizes = quotients.map(magnitude), places = ZIGZAG.map(([u, v]) => 8 * u + v);
    const some = places.map((at, k) => k ? sizes[at].gt(nones[at]) : BoolVal(false));
    const stays = places.map((at, k) => And(some[k], Or(sizes[at].gt(weaks[at]), ...[-2, -1, 1, 2].filter(by => k + by in some).map(by => some[k + by]))));
    return { sizes, levels: places.map(at => jpegProduct(quotients[at], shifts[at])), stays };
}

/** A number that has 16 bits in the code */
const sixteen = x => signed(lowest(x, 16));
/** Any numbers in this range instead of these terms, as a cut */
const anyOf = (terms, high) => [terms.map(term => ({ term, low: 0, high }))];

/** Numbers on the way that the code writes for the statements behind them. They only have to be what it calculates. */
function* asCalculated(m, name, numbers) {
    m[name] ??= numbers;
    yield* numbers.map((x, i) => [x, m[name][i]]);
}

/** The tables of a division with any numbers. No factor is negative, and weak levels have the larger limit: none_below_weak in
 * native/proofs/Spec/JpegWritten.lean. */
function anyDivision(m, address) {
    const numbers = name => many(64, k => ZeroExt(1, m.unknown(`${name}${k}_`, 15)));
    const tables = ["factor", "shift", "none", "weak", "eight", "scale", "half"].map(numbers);
    tables[3] = zip(tables[2], tables[3]).map(([none, weak]) => If(none.gt(weak), none, weak));
    tables.forEach((values, i) => m.write(address + 128 * i, values, 16));
    const [factors, shifts, nones, weaks, eights, scales, halves] = tables.map(values => values.map(signed));
    const [mean, rest] = ["mean", "rest"].map((name, i) => {
        const value = ZeroExt(1, m.unknown(name, 31));
        m.write(address + 7 * 128 + 4 * i, [value], 32);
        return value;
    });
    return { factors, shifts, nones, weaks, eights, scales, halves, mean, rest };
}

// The levels that the code makes from any strengths are those of jpegWritten. In the masks is a bit for each level that stays, and for
// each one that is at least 2. The mean has its own place.
proof("MAKE_JPEG", [[]], function* jpeg_divided(execute) {
    const prepare = m => {
        m.strengths = samples(m, "strength", IN, 64, 16);
        m.lost = samples(m, "lost", IN + 0x80, 8, 16);
        m.division = anyDivision(m, ABOVE);
        return [IN, ABOVE, IN + 0x80, OUT, MORE, MORE + 0x100];
    };
    for (const m of execute(prepare)) {
        const bytes = m.read(OUT, 64), [mean] = m.read(MORE + 0x100, 1, 16), [ones, twos] = m.read(MORE, 2, 64), bit = x => If(x, BitVecVal(1, 1), BitVecVal(0, 1));
        const { sizes, levels: exact, stays } = jpegWritten({ strengths: m.strengths.map(signed), ...m.division }), levels = exact.map(sixteen);
        const near = k => anyOf([-2, -1, 0, 1, 2].map(by => k + by).filter(k => k in ZIGZAG).map(k => sizes[jpegPlace(k)]), 32767), level = k => anyOf([lowest(levels[k], 16)], 65535);
        yield* levels.map((x, k) => [bytes[k], k ? low8(limited(x, -128, 127)) : byte(0), level(k)]);
        yield [mean, lowest(levels[0], 16)];
        yield* stays.map((x, k) => [Extract(k, k, ones), bit(x), near(k)]);
        yield* levels.map((x, k) => [Extract(k, k, twos), k ? bit(magnitude(x).gt(1)) : BitVecVal(0, 1), level(k)]);
        const most = levels.slice(1).map(magnitude);
        yield [m.returned, oneIf(Or(...m.lost.map(x => x.ne(0)), ...most.map(x => x.ge(124)))), anyOf(most, 32767)];
    }
});

/** The levels, masks and mean of a block are those that jpeg_divided() has made at this address. */
function* areDivided(m, { bytes, masks, mean }, address) {
    const copy = [...m.read(address, 64), ...m.read(address + 128, 2, 64), ...m.read(address + 256, 1, 16)];
    yield* asCalculated(m, "copy", copy);
    yield* [...bytes, ...masks, mean].map((x, i) => [x, copy[i]]);
}

proof("MAKE_JPEG", [[]], function* jpeg_written(execute) {
    const stride = 24, prepare = m => {
        m.samples = jpegSquare(m, stride);
        m.division = anyDivision(m, ABOVE);
        return [IN, stride, ABOVE, OUT, MORE, MORE + 0x100, LAST];
    };
    for (const m of execute(prepare)) {
        const bytes = m.read(OUT, 64), masks = m.read(MORE, 2, 64), [mean] = m.read(MORE + 0x100, 1, 16);
        const strengths = m.read(LAST, 64, 16), levels = jpegWritten({ strengths: strengths.map(signed), ...m.division }).levels.map(sixteen);
        yield* strengthsAreNear(strengths, m.samples);
        const all = m.samples.flat();
        if (areSame(m, all, all.map(() => all[0]))) {
            // A block of one color has these strengths. So no level stays, and nobody looks at them: they are as they were.
            const exact = range(0, 64).map(k => k ? word(0) : whole(all[0]).mul(256).sub(32768)), file = jpegWritten({ strengths: exact, ...m.division });
            yield* strengths.map((x, k) => [x, low16(exact[k])]);
            yield Not(Or(file.stays));
            yield* [[masks[0], 0], [masks[1], 0], [mean, lowest(file.levels[0], 16)]];
            yield* asCalculated(m, "rest", m.read(LAST + 128, 258));
            yield [m.returned, 0];
            continue;
        }
        yield* areDivided(m, { bytes, masks, mean }, LAST + 128);
        yield [m.returned, oneIf(Or(levels.slice(1).map(x => magnitude(x).ge(124)))), anyOf(levels.map(x => lowest(x, 16)), 65535)];
    }
});

proof("MAKE_JPEG", [[], ["marked"]], function* jpeg_exact(execute, marked) {
    // The four calls to mark_large see both empty and nonempty masks.
    // For the latter, include both ends and signs at the threshold.
    const group = [124, ...many(14, k => k % 2 ? 123 : -123), -124];
    const bytes = many(64, k => byte(marked ? group[k % 16] : 0));
    const stride = 24, prepare = m => {
        m.samples = jpegSquare(m, stride);
        m.division = anyDivision(m, ABOVE);
        m.write(MORE, bytes);
        return [IN, stride, ABOVE, MORE, OUT, LAST];
    };
    for (const m of execute(prepare)) {
        const strengths = m.read(LAST, 64, 16), exact = m.read(OUT, 64, 16);
        yield* strengthsAreNear(strengths, m.samples);
        const { levels } = jpegWritten({ strengths: strengths.map(signed), ...m.division });
        const after = m.read(MORE, 64);
        for (const [k, [u, v]] of ZIGZAG.entries()) {
            const x = exact[8 * u + v];
            yield [x, lowest(levels[k], 16)];
            if (marked && (k % 16 === 0 || k % 16 === 15)) {
                // Follow the signed load too. The byte can then be checked
                // for any level, independently of the transform that made it.
                const level = extended(x, 32, true), amount = magnitude(level).and(3).or(124);
                yield [level, levels[k]];
                yield [after[k], low8(If(level.lt(0), amount.neg(), amount))];
            } else yield [after[k], bytes[k]];
        }
    }
});

// Bytes from 124 on, whose exact levels are somewhere else, tell only their sign and their two lowest bits. The other ones
// stay as they are.
proof("MAKE_JPEG", [[0, 1], [16, 0], [32, 15], [48, 7], [0, 3, 4], [16, 0, 9, 15], [48, ...range(0, 16)], [32]], function* jpeg_large(execute, start, ...large) {
    const prepare = m => {
        m.exact = samples(m, "e", ABOVE, 64, 16);
        m.levels = samples(m, "l", IN, 64, 8, { used: 7 });
        for (let k = 0; k < 16; k++) {
            if (large.includes(k)) m.levels[start + k] = byte([124, -124, 127, -128][k % 4]);
            else if (k % 3 === 0) m.levels[start + k] = byte([123, -123][k % 2]);
        }
        m.write(IN, m.levels);
        return [IN, ABOVE, start];
    };
    for (const m of execute(prepare)) {
        for (const [k, [result, before, [u, v]]] of zip(m.read(IN, 64), m.levels, ZIGZAG).entries()) {
            const level = signed(m.exact[8 * u + v]), amount = magnitude(level).and(3).or(124);
            yield [result, large.includes(k - start) ? low8(If(level.lt(0), amount.neg(), amount)) : before];
        }
    }
});

// Scans with less exact levels: which ones are at least 4, without their sign
proof("MAKE_JPEG", [[0], [1], [2]], function* jpeg_fourth(execute, n) {
    const prepare = m => {
        m.levels = samples(m, "l", IN, 64 * n);
        // Without any wave, the levels are still those of another row.
        m.waves = samples(m, "w", ABOVE, n, 64);
        return [IN, ABOVE, n, OUT];
    };
    for (const m of execute(prepare)) {
        const masks = m.read(OUT, n, 64);
        yield* m.levels.map((level, i) => [Extract(i % 64, i % 64, masks[i >> 6]), If(And(m.waves[i >> 6].ne(0), magnitude(signed(level)).ge(4)), BitVecVal(1, 1), 0)]);
    }
});

// T.81, tables F.1 and F.2: how many bits a number needs without its sign. They follow its code. Those of a negative number are
// the ones of the number before it.
const bitsFor = (size, most) => range(0, most).reduceRight((bits, n) => If(size.lt(1 << n), word(n), bits), word(most));
const plainBits = (x, size) => If(x.lt(0), x.sub(1), x).and(word(1).shl(size).sub(1));
// The bits of a token below its kind have a value that fits into as many bits as the kind says: its lowest four bits, see
// meaning_of(). Otherwise pack() would change the code in front of them.
const fits = (token, plain) => ULT(token.and((1 << plain) - 1), word(1).shl(LShR(token, plain).and(15)));
const MEANING = relies("jpeg-writer.c", "return (Meaning) { 2 + set, high << 4 | (type == LAST ? 1 : low), smaller(low, plain) };");

// A token for each level of a scan with first bits: 16 times the zeros in front of it plus its size, and then its bits. An end of
// blocks has the token 0. Tokens for more than 15 zeros or for levels from 124 on are odd, and other code makes them.
const NO_FRONT = 255;
proof("MAKE_JPEG", pairs(range(0, 33), [...pairs([0, 1, 2], [NO_FRONT, 8]), [2, 5]]).map(([n, settings]) => [n, ...settings]),
    relies("jpeg-writer.c", "enum { NO_FRONT = 255 };"), relies("jpeg-writer.c", "LARGE = 124,"), MEANING, function* jpeg_first(execute, n, low, front) {
    // Behind the last entry are others, whose tokens nobody uses.
    const all = n + upTo(n, 16);
    const prepare = m => {
        m.places = samples(m, "p", IN, all + 1);
        m.levels = samples(m, "l", ABOVE, all);
        // Each block with levels has an end in front of them, so that there are never more than 62 zeros between two entries.
        m.ends = m.levels.map((level, i) => Or(level.eq(0), front === NO_FRONT ? BoolVal(false) : m.places[i + 1].and(63).eq(front)));
        m.zeros = m.levels.map((_, i) => whole(m.places[i + 1].sub(m.places[i]).sub(1)));
        m.assumed = many(n, i => Or(m.ends[i], m.zeros[i].lt(63)));
        m.choose = () => {
            const chosen = {};
            for (let i = 0, place = chosen.p0 = random.some(256); i < all; i++) {
                if (i >= n) {
                    chosen[`p${i + 1}`] = random.some(256);
                    chosen[`l${i}`] = random.some(256);
                    continue;
                }
                chosen[`p${i + 1}`] = place = (place + 1 + random.some(random.often(90) ? 4 : 62)) % 256;
                chosen[`l${i}`] = random.often(20) ? 0 : random.one([1, 255]) * (random.often(95) ? random.one([1, 2, 5, 17, 60, 123]) : 127) % 256;
            }
            return chosen;
        };
        m.scratch(OUT + 2 * n, 2 * (all - n));
        return [IN, ABOVE, n, low, front, OUT, MORE];
    };
    for (const m of execute(prepare)) {
        const results = m.read(OUT, n, 16), bits = m.read(MORE, all / 8), odds = [];
        for (let i = 0; i < all; i++) {
            const isEnd = m.ends[i], zeros = m.zeros[i], level = signed(m.levels[i]), amount = LShR(magnitude(level), low);
            const value = If(level.lt(0), amount.neg(), amount), size = bitsFor(amount, 7);
            // Padding can trigger a join, but cannot remove one. The high bit after the
            // byte addition of 112 is set for distances from 16 through 143.
            const wide = i < n ? zeros.gt(15) : And(zeros.gt(15), zeros.lt(144));
            const isOdd = And(Not(isEnd), Or(wide, magnitude(level).ge(124)));
            odds.push(isOdd);
            yield [Extract(i % 8, i % 8, bits[i >> 3]), If(isOdd, BitVecVal(1, 1), 0)];
            if (i >= n) continue;
            yield Or(isOdd, whole(results[i]).eq(If(isEnd, word(0), zeros.shl(12).add(size.shl(8)).add(plainBits(value, size)))));
            yield Or(isOdd, fits(whole(results[i]), 8));
        }
        yield [m.returned, oneIf(Or(odds))];
    }
});

// A full chunk has 256 groups. The place wraps every four squares, but the source
// level does not. Check every group number with a free mask and all eight signed
// bytes. Also follow the two stores of a later group across the first one's padding.
proof("MAKE_JPEG", [...range(0, 256).map(k => [k]), [0, 1], [7, 8], [31, 32], [0, 255], [31, 255], [32, 255], [254, 255]],
    relies("jpeg-writer.c", "GROUPS = CHUNK * SIDE, ENTRIES = CHUNK * SQUARE, FRONT = 16,"), function* jpeg_groups(execute, first, second = -1) {
    const groups = second < 0 ? [first] : [first, second];
    const prepare = m => {
        m.stackChoices = 9;
        m.storeLog = [];
        m.flags = samples(m, "flags", ABOVE, groups.length);
        m.sources = groups.map((group, i) => samples(m, "level" + i + "_", IN + 8 * group, 8));
        m.scratch(OUT, 8);
        return [IN, ABOVE, first, second, OUT];
    };
    for (const m of execute(prepare)) {
        const [level, place] = m.read(OUT, 2, 32).map(t => Number(simplify(t).value));
        if (Math.abs(level - place) < 8 * groups.length) throw new Error("overlapping JPEG group lists");
        const writes = start => {
            const end = start + 8 * groups.length;
            if (!m.module.stack.has(start) || !m.module.stack.has(end - 1)) throw new Error("missing group list on the stack");
            const list = m.storeLog.filter(w => w.choices.some(a => a < end && a + w.parts.length > start));
            if (list.length !== groups.length || list.some(w => w.parts.length !== 8)) throw new Error("unexpected group stores");
            return list;
        };
        const levels = writes(level), places = writes(place);
        let count = word(0);
        for (const [i, group] of groups.entries()) {
            yield [levels[i].address, ZeroExt(32, count).add(level)];
            yield [places[i].address, ZeroExt(32, count).add(place)];
            const at = (stores, j) => term(join([stores[i].parts[j]]), 8);
            let rank = word(0);
            for (let k = 0; k < 8; k++) {
                const marked = m.flags[i].and(1 << k).ne(0);
                const matches = j => And(rank.eq(j), at(levels, j).eq(m.sources[i][k]), at(places, j).eq((8 * group + k) & 255));
                yield Or(Not(marked), ...many(k + 1, matches));
                rank = rank.add(oneIf(marked));
            }
            count = count.add(rank);
        }
        yield [m.returned, count];
    }
});

function jpegOwnInputs(m, n) {
    const all = Math.ceil(n / 16) * 16;
    // The high half of the second group starts after at most 24 kept entries.
    m.stackChoices = 25;
    m.levels = many(all, i => m.unknown(`level${i}`, i < n ? 16 : 8));
    m.write(IN, m.levels.map((level, i) => {
        if (i >= n) return level;
        const x = signed(level), size = magnitude(x), marked = size.and(3).or(124);
        return low8(If(size.lt(124), x, If(x.lt(0), marked.neg(), marked)));
    }));
    m.places = samples(m, "place", ABOVE, all);
}

// The current magnitude is in units of the scan. Only zero (an end) and one (a new sign) have a token.
// Correction bits are stored from the high end of each group. The last group may have fewer than sixteen entries.
// At 124 and above, mark_large has already replaced a saturated byte with the sign, 124 and the lowest two bits.
// Start from the full signed level and compare the masks against that value, including the most negative one.
proof("MAKE_JPEG", pairs(range(0, 33), [0, 1]), relies("jpeg-writer.c", "LARGE = 124,"), function* jpeg_own(execute, n, low) {
    const groups = Math.ceil(n / 16);
    const prepare = m => {
        jpegOwnInputs(m, n);
        return [IN, ABOVE, n, low, OUT, MORE];
    };
    for (const m of execute(prepare)) {
        const mine = m.read(OUT, groups, 16), bits = m.read(MORE, groups, 16);
        const own = [], gaps = [];
        for (const [i, level] of m.levels.entries()) {
            const amount = LShR(magnitude(signed(level)), low);
            const token = i < n ? amount.lt(2) : BoolVal(false);
            own.push(token);
            const k = i % 16, j = Math.floor(i / 16);
            yield [Extract(k, k, mine[j]), If(token, BitVecVal(1, 1), 0)];
            yield [Extract(15 - k, 15 - k, bits[j]), Extract(0, 0, amount)];
            if (k === 15) gaps.push(Not(Or(own.slice(i - 15))));
        }
        const gap = gaps.length ? oneIf(Or(gaps)).shl(16) : word(0);
        yield [m.returned, Sum([gap, ...own.map(oneIf)])];
    }
});

// Each pair of vector stores starts at the count of earlier signs and ends. Of the eight pairs in this
// vector, the live prefix contains exactly these entries in order. A later store can only touch its padding.
// The two addresses are bookkeeping for the trace, never part of the file.
proof("MAKE_JPEG", pairs(range(1, 33), [0, 1]), relies("jpeg-writer.c", "LARGE = 124,"), function* jpeg_compact(execute, n, low) {
    const prepare = m => {
        jpegOwnInputs(m, n);
        m.scratch(OUT, 8);
        m.storeLog = [];
        m.choose = () => {
            const x = {};
            for (let i = 0; i < n; i++) x[`level${i}`] = random.often(60) ? random.one([0, 1, 2, 65535]) : random.some(65536);
            return x;
        };
        return [IN, ABOVE, n, low, OUT];
    };
    for (const m of execute(prepare)) {
        const all = Math.ceil(n / 16) * 16;
        const [where, bits] = m.read(OUT, 2, 32).map(w => Number(simplify(w).value));
        if (Math.abs(where - bits) < 2 * all) throw new Error("the packed arrays must be separate");
        const writes = addr => {
            if (!m.module.stack.has(addr) || !m.module.stack.has(addr + 2 * all - 1)) throw new Error("missing list on the stack");
            // Include every store that can reach even one byte of these slots.
            const list = m.storeLog.filter(w => w.choices.some(a => a + w.parts.length > addr && a < addr + 2 * all));
            if (list.length !== all / 8 || list.some(w => w.parts.length !== 16)) throw new Error("unexpected list stores: " + list.map(w => w.parts.length));
            return list;
        };
        const places = writes(where), last = writes(bits);
        const size = m.levels.slice(0, n).map(level => LShR(magnitude(signed(level)), low));
        const marks = size.map(x => oneIf(x.lt(2)));
        for (let k = 0; k < all; k += 8) {
            const count = k ? Sum(marks.slice(0, k)) : word(0);
            const offset = ZeroExt(32, count).shl(1);
            yield [places[k / 8].address, offset.add(where)];
            yield [last[k / 8].address, offset.add(bits)];
        }
        yield [m.returned, Sum(marks)];
        // The most recent bit is at the bottom. The high two places are reserved for end and sign.
        let recent = word(0);
        for (let start = 0; start < n; start += 8) {
            let rank = word(0);
            const at = (stores, j) => whole(term(join(stores[start / 8].parts.slice(2 * j, 2 * j + 2)), 16));
            for (let i = start; i < Math.min(n, start + 8); i++) {
                const end = size[i].eq(0);
                const position = whole(m.places[i]).or(i << 8);
                const sign = oneIf(signed(m.levels[i]).lt(0)).shl(15);
                const expected = recent.or(sign).or(oneIf(end).shl(14));
                const match = j => And(rank.eq(j), at(places, j).eq(position), at(last, j).eq(expected));
                yield Or(size[i].ge(2), ...many(i - start + 1, match));
                rank = rank.add(marks[i]);
                recent = recent.shl(1).and(0x3fff).or(If(end, word(1), size[i].and(1)));
            }
        }
    }
});

// An end also occurs before the first sign. There need not be a one in front of its corrections.
// When the byte difference wraps to zero, mark_gaps takes over. Check even this unused result.
function* jpegEnds(execute) {
    const prepare = m => {
        m.own = samples(m, "own", IN, 9, 16);
        m.bits = many(8, i => m.unknown(`bits${i}`, 16).or(0x4000));
        m.write(ABOVE, m.bits, 16);
        // Exercise every result byte in rehearsals. The proof still allows all 256 differences.
        m.choose = () => {
            let number = random.some(256);
            return Object.fromEntries(many(9, i => [`own${i}`, ((number += random.some(15)) & 255) << 8 | random.some(256)]));
        };
        return [IN, ABOVE, 8, OUT, MORE];
    };
    for (const m of execute(prepare)) {
        const tokens = m.read(OUT, 8, 32), [marks] = m.read(MORE, 1), odds = [];
        for (let i = 0; i < 8; i++) {
            const step = whole(Extract(15, 8, m.own[i + 1]).sub(Extract(15, 8, m.own[i])));
            const long = step.gt(14), width = If(step.eq(0), word(0), step.sub(1));
            const bits = whole(m.bits[i]).and(word(1).shl(width).sub(1));
            const token = step.add(255).shl(23).or(bits);
            odds.push(long);
            yield [Extract(i, i, marks), If(long, BitVecVal(1, 1), 0)];
            yield [LShR(tokens[i], 23), step.add(255)];
            yield Or(long, tokens[i].eq(token));
            yield Or(long, fits(tokens[i], 23));
        }
        yield [m.returned, oneIf(Or(odds))];
    }
}

// The same for scans of last bits, whose tokens have 32 bits. An entry has its place in a block, and its number among all levels.
// Those with last bits are only the numbers between two of these. last_bits: the last bits of the 14 entries before this one, the
// nearest one lowest, and in the two highest bits whether it's an end, and whether it's negative.
//
// A new level needs 16 times the zeros in front of it plus its number of last bits plus 1, then its sign and these last bits. An
// end has 256 plus the number of last bits.
proof("MAKE_JPEG", [[0], [1], [8], [11], [16], [8, "ends"], ...range(1, 16).filter(n => n !== 8).map(n => [n, "tail"])], relies("jpeg-writer.c", "END = 256, MOST_LAST = 13,"), relies("jpeg-writer.c", "MORE_KIND = 23,"), MEANING, function* jpeg_last(execute, n, mode) {
    if (mode === "ends") return yield* jpegEnds(execute);
    const all = n + upTo(n, 8), used = mode === "tail" ? n : all;
    const prepare = m => {
        m.own = samples(m, "own", IN, all + 1, 16);
        m.bits = samples(m, "bits", ABOVE, all, 16);
        // What list_own() makes sure of: the last bit of the entry before is 1. A new level isn't further away than a block is long.
        m.steps = many(all, i => [0, 8].map(at => whole(Extract(at + 7, at, m.own[i + 1]).sub(Extract(at + 7, at, m.own[i])))));
        m.assumed = m.steps.slice(0, used).flatMap(([places, numbers], i) => [numbers.ge(1), Or(numbers.gt(14), LShR(whole(m.bits[i]), numbers.sub(1)).and(1).eq(1)),
            Or(isEndOf(m.bits[i]), And(places.lt(64), numbers.lt(64), places.ge(numbers)))]);
        let run = 0;
        m.choose = () => {
            // Exercise an ordinary token at every position in the first rehearsal.
            const ordinary = run++ === 0, chosen = { own0: 0xff00 };
            for (let i = 0, place = 0, number = 0xff; i < all; i++) {
                if (i >= used) {
                    chosen[`own${i + 1}`] = random.some(65536);
                    chosen[`bits${i}`] = random.some(65536) | (i === all - 1 ? 0x4000 : 0);
                    continue;
                }
                const isEnd = random.often(30), step = ordinary ? random.between(1, 14) : isEnd ? random.between(1, 20) : random.between(1, random.one([3, 16, 40])), last = random.between(0, 0x3fff);
                place += isEnd ? random.some(256) : step + random.some(Math.min(ordinary ? 16 : 20, 64 - step));
                number += step;
                chosen[`own${i + 1}`] = number % 256 << 8 | place % 256;
                chosen[`bits${i}`] = isEnd << 14 | random.some(2) << 15 | last | (step < 15 ? 1 << step - 1 : 0);
            }
            return chosen;
        };
        m.scratch(OUT + 4 * n, 4 * (all - n));
        return [IN, ABOVE, n, OUT, MORE];
    };
    const isEndOf = bits => Extract(14, 14, bits).eq(1);
    for (const m of execute(prepare)) {
        const tokens = m.read(OUT, n, 32), odd = m.read(MORE, all / 8), odds = [];
        for (let i = 0; i < all; i++) {
            // Unused entries can have arbitrary places and numbers. In particular the relaxed dot product
            // can give any result for them. Their flags may request a join, but never cancel a real one.
            if (i >= used) {
                const [places, numbers] = m.steps[i], end = isEndOf(m.bits[i]), long = numbers.gt(14);
                const mark = Extract(i % 8, i % 8, odd[i >> 3]).eq(1);
                // Entries with a long run or an end do not depend on the dot product. Otherwise both
                // operands of each lane are unambiguous for a place distance below 128.
                const exact = Or(long, end, places.lt(128));
                const far = places.mul(16).gt(numbers.mul(15).add(255));
                yield Implies(exact, mark.eq(Or(long, And(Not(end), far))));
                odds.push(mark);
                continue;
            }
            const isEnd = isEndOf(m.bits[i]), [places, numbers] = m.steps[i], last = numbers.sub(1), zeros = places.sub(numbers);
            const isOdd = Or(last.gt(13), And(Not(isEnd), zeros.gt(15))), isNegative = Extract(15, 15, m.bits[i]).eq(1);
            const own = whole(m.bits[i]).and(word(1).shl(last).sub(1));
            const token = If(isEnd, last.add(256).shl(23).add(own), zeros.shl(4).add(numbers).shl(23).add(If(isNegative, 0, word(1).shl(last))).add(own));
            odds.push(isOdd);
            yield [Extract(i % 8, i % 8, odd[i >> 3]), If(isOdd, BitVecVal(1, 1), 0)];
            if (i >= n) continue;
            yield Or(isOdd, tokens[i].eq(token));
            yield Or(isOdd, fits(tokens[i], 23));
        }
        yield [m.returned, oneIf(Or(odds))];
    }
});

// A gray DC scan can begin partway through a row, and its final vector can have
// any number of unused lanes. The next call uses the last real mean. The two
// color predictors are unrelated to the scan and must retain all their bits.
proof("MAKE_JPEG", [...range(1, 17).map(n => [7, n]), [0, 1], [0, 8], [0, 17], [13, 25]],
    relies("jpeg-writer.c", "MEAN_PLAIN = 11"), function* jpeg_gray_means(execute, first, n) {
    const prepare = m => {
        m.margin(IN, 2 * first);
        m.means = samples(m, "mean", IN + 2 * first, n, 16, { used: 11, margin: 14 });
        m.last = samples(m, "last", ABOVE, 3, 32);
        m.assumed = [within(m.last[0], -1024, 1023)];
        m.scratch(OUT + 2 * n, 14);
        return [IN, first, n, OUT, ABOVE];
    };
    for (const m of execute(prepare)) {
        yield [m.returned, n];
        let prior = m.last[0];
        const tokens = m.read(OUT, n, 16);
        for (const [i, mean] of m.means.map(signed).entries()) {
            const change = mean.sub(prior), size = bitsFor(magnitude(change), 11);
            yield [whole(tokens[i]), size.shl(11).add(plainBits(change, size))];
            yield fits(whole(tokens[i]), 11);
            prior = mean;
        }
        yield* zip(m.read(ABOVE, 3, 32), [prior, m.last[1], m.last[2]]);
    }
});

// T.81, F.1.2.1: the mean of a block is written as the change since the block of the same component before it. An MCU has one or
// four blocks of brightness, and one of each color. A token has the size of the change in front of its 11 bits, and the highest
// bit for colors.
proof("MAKE_JPEG", pairs([1, 2], [1, 4, 8, 9]), relies("jpeg-writer.c", "if (type == MEANS)\n\t\treturn (Meaning) { high & 1, low, low };"), function* jpeg_means(execute, per, n) {
    const mcus = 16, parts = per === 2 ? 6 : 3, all = Math.ceil(n / 8) * 8;
    // Where the means of a part are: rows of blocks, and how many of them follow each other in an MCU
    const placeOf = (part, i) => per === 1 ? part * mcus + i : part < 4 ? 2 * mcus * (part >> 1) + 2 * i + part % 2 : part * mcus + i;
    const prepare = m => {
        m.means = Array(parts * mcus);
        for (let i = 0; i < n; i++) for (let part = 0; part < parts; part++) m.means[placeOf(part, i)] = m.unknown(`x${part}_${i}`, 16);
        for (let i = 0; i < m.means.length; i++) if (m.means[i]) m.write(IN + 2 * i, [m.means[i]], 16);
        for (let i = 0; i < m.means.length; i++) if (!m.means[i]) m.margin(IN + 2 * i, 2);
        m.margin(IN + 2 * m.means.length, 32);
        m.last = samples(m, "last", ABOVE, 3, 32);
        m.assumed = [...m.means.filter(Boolean).map(signed), ...m.last].map(x => within(x, -1024, 1023));
        m.scratch(OUT + 2 * parts * n, 2 * parts * (all - n) + 16);
        return [IN, mcus, n, per, OUT, ABOVE];
    };
    for (const m of execute(prepare)) {
        const before = [...m.last], out = m.read(OUT, parts * n, 16);
        yield [m.returned, parts * n];
        for (let i = 0; i < n; i++) {
            for (let part = 0; part < parts; part++) {
                const component = Math.max(part - parts + 3, 0), mean = signed(m.means[placeOf(part, i)]), change = mean.sub(before[component]), size = bitsFor(magnitude(change), 11);
                before[component] = mean;
                yield [whole(out[parts * i + part]), word(component ? 1 << 15 : 0).add(size.shl(11)).add(plainBits(change, size))];
                yield fits(whole(out[parts * i + part]), 11);
            }
        }
        yield* zip(m.read(ABOVE, 3, 32), before);
    }
});

/* ---- WebP: RFC 6386 and the specification of the lossless format ---- */

proof("PLANES", [[0], [1]], function* planes_range(execute, color) {
    for (const n of [...range(0, 18), 24, 25, 32, 33, 40]) {
        const prepare = m => {
            m.samples = samples(m, "x", IN, n, 8, { margin: 7 });
            m.scratch(OUT + n, 7);
            return [IN, OUT, n, color];
        };
        for (const m of execute(prepare)) {
            for (const [x, y] of zip(m.samples.map(whole), m.read(OUT, n).map(whole))) {
                // 219 or 224 steps instead of 255, at most 0.502 away from the exact number
                const exact = color ? x.sub(128).mul(224).add(128 * 255) : x.mul(219).add(16 * 255);
                yield within(y.mul(255).sub(exact), -128, 128);
            }
        }
    }
});

proof("LOSSLESS", [[]], function* lossless_rests(execute) {
    const prepare = m => {
        m.pixels = samples(m, "x", IN, 16);
        return [IN, OUT];
    };
    for (const m of execute(prepare)) {
        // Without green, then the difference to the average of left and above
        const plain = m.pixels.map((x, i) => i % 2 ? x : x.sub(m.pixels[i - i % 4 + 1])), average = (a, b) => low8(LShR(whole(a).add(whole(b)), 1));
        const out = m.read(OUT, 16);
        for (let c = 0; c < 4; c++) {
            yield [out[c], plain[c].sub(c === 3 ? 255 : 0)];
            yield [out[4 + c], plain[4 + c].sub(plain[c])];
            yield [out[8 + c], plain[8 + c].sub(plain[c])];
            yield [out[12 + c], plain[12 + c].sub(average(plain[8 + c], plain[4 + c]))];
        }
    }
});

// A bit for each byte or pixel: whether it equals the one that is d before it. Zeros follow, so that nobody finds a longer
// run.
proof("LOSSLESS", pairs([1, 4], [[1, 1], [3, 2], [17, 1], [20, 20], [33, 32], [40, 5], [50, 17], [64, 16]]).map(x => x.flat()), function* lossless_mask(execute, bytes, n, d) {
    const prepare = m => {
        m.items = samples(m, "x", IN, n, 8 * bytes);
        return [IN, n, d, OUT, bytes];
    };
    for (const m of execute(prepare)) {
        const size = 2 * Math.max(Math.floor((d + 15) / 16), Math.floor(n / 16)) + 10;
        for (const [i, eight] of m.read(OUT, size).entries()) {
            yield [eight, bitsOf(many(8, bit => 8 * i + bit).map(k => d <= k && k < n ? m.items[k].eq(m.items[k - d]) : false))];
        }
    }
});

/** A bit for each condition, the first one in the lowest bit */
const bitsOf = conditions => Concat(conditions.map(x => If(x, BitVecVal(1, 1), BitVecVal(0, 1))).reverse());

/** How many in a row equal those which are so far before them, up to most */
const equalOnes = (items, distance, most) => range(0, most).reduceRight((length, k) => If(items[distance + k].ne(items[k]), word(k), length), word(most));

// How many bytes equal those which are this far before them, up to most
proof("LOSSLESS", [[1, 5], [3, 16], [20, 17], [1, 40], [4, 48]], function* lossless_length(execute, distance, most) {
    const prepare = m => {
        // The code compares up to 15 bytes more, which must not matter.
        m.bytes = samples(m, "x", IN, distance + most + 15);
        return [IN, distance, 0, most];
    };
    for (const m of execute(prepare)) yield [m.returned, equalOnes(m.bytes, distance, most)];
});

// An alpha value without its prediction: left + above - corner within a byte, or the left one. The first one of a row has the one above
// it instead, and in the first row, everything has the left one. Nothing predicts the very first one, which stays as it is.
proof("LOSSLESS", pairs([[0], [1]], pairs([[0], [1]], [[1], [2], [16], [17], [18], [33], [35]]).map(x => x.flat())).map(x => x.flat()), function* lossless_filtered(execute, horizontal, first, w) {
    const prepare = m => {
        m.row = samples(m, "x", IN, w);
        m.above = first ? [] : samples(m, "above", ABOVE, w);
        return [IN, first ? 0 : ABOVE, w, OUT, horizontal];
    };
    for (const m of execute(prepare)) {
        const { row, above } = m, guess = x => x === 0 ? above[0] : first || horizontal ? row[x - 1] : pixel(whole(row[x - 1]).add(whole(above[x])).sub(whole(above[x - 1])));
        for (const [i, result] of m.read(OUT + first, w - first).entries()) yield [result, row[first + i].sub(guess(first + i))];
    }
});

// Two neighbours in one byte, the left one in the lower bits. All of them have so few bits. An odd row ends with a single
// one.
proof("LOSSLESS", [...pairs([[1, 3], [2, 2], [15, 2], [16, 1], [18, 2], [33, 1]], [1, 2, 4]).map(x => x.flat()), [34, 1, 4], [49, 1, 2], [50, 1, 1]],
    function* lossless_join(execute, w, h, bits) {
        const half = Math.ceil(w / 2);
        const prepare = m => {
            m.items = many(h, y => many(w, x => ZeroExt(8 - bits, m.unknown(`x${y}_${x}`, bits))));
            m.write(IN, m.items.flat());
            m.margin(IN + w * h, 32);
            m.scratch(OUT + half * h, 32);
            return [IN, w, h, bits, OUT];
        };
        for (const m of execute(prepare)) {
            yield [m.returned, half * h];
            for (const [y, row] of m.items.entries()) {
                for (const [x, result] of m.read(OUT + y * half, half).entries()) yield [result, row[2 * x].or(row[2 * x + 1]?.shl(bits) ?? 0)];
            }
        }
    });

// An index is the green value of a pixel.
proof("LOSSLESS", [[1], [8], [21]], function* lossless_spread(execute, n) {
    const prepare = m => {
        m.items = samples(m, "x", IN, n);
        m.margin(IN + n, 8);
        m.scratch(OUT + 4 * n, 32);
        return [IN, n, OUT];
    };
    for (const m of execute(prepare)) yield* zip(m.read(OUT, 4 * n), m.items.flatMap(x => [byte(0), x, byte(0), byte(0)]));
});

/** The predictions of the lossless format that the writer uses: RFC 9649, section 4.1. Pixels are lists of four numbers. */
export function losslessPrediction(mode, left, above, corner) {
    const average = left.map((a, i) => LShR(a.add(above[i]), 1)), near = x => whole(pixel(x));
    if (mode === 1) return left;
    if (mode === 2) return above;
    if (mode === 7) return average;
    if (mode === 11) {
        // The distances of the estimate left + above - corner to both of them
        const distance = a => Sum(a.map((x, i) => whole(difference(low8(x), low8(corner[i])))));
        return left.map((a, i) => If(distance(above).lt(distance(left)), a, above[i]));
    }
    if (mode === 12) return left.map((a, i) => near(a.add(above[i]).sub(corner[i])));
    const half = x => If(x.lt(0), x.neg().shr(1).neg(), x.shr(1)); // rounded towards zero
    return average.map((a, i) => near(a.add(half(a.sub(corner[i])))));
}

/** Section 4.3. These may be differences, whose lowest 8 bits count. */
const withoutGreen = ([blue, green, red, alpha]) => [blue.sub(green), green, red.sub(green), alpha].map(low8);

/** How far two bytes are from each other. lossless_tile() proves that this is the same as the usual formula. The solver
 * knows this one from the code. */
export const difference = (x, y) => LANES.sub_sat_u(x, y).or(LANES.sub_sat_u(y, x));

export const LOSSLESS_MODES = [1, 2, 7, 11, 12, 13];

// A decoder that adds green, and then the prediction, gets the pixels again. The rows can be the next ones, or some of a
// tile.
proof("ANY_COLORS", pairs(range(0, 6), [[1, 21], [3, 21], [2, 50]]).map(x => x.flat()),
    relies("vp8l-any.c", "static const uint8_t mode_numbers[8] = { 1, 2, 7, 11, 12, 13 };"),
    function* lossless_tile(execute, mode, rows, step) {
        const x = BitVec("x", 8), y = BitVec("y", 8);
        yield [difference(x, y), If(ULT(x, y), y.sub(x), x.sub(y))];
        const stride = 21, room = 18;
        const prepare = m => {
            m.lines = {};
            for (const line of range(0, rows).flatMap(y => [y * step, y * step + stride])) {
                if (m.lines[line]) continue;
                m.margin(IN + 4 * line, 12);
                m.lines[line] = fours(samples(m, `p${line}_`, IN + 4 * line + 12, 4 * 17));
            }
            return [mode, IN, stride, step, rows, OUT, room];
        };
        for (const m of execute(prepare)) {
            const alphas = [];
            for (let y = 0; y < rows; y++) {
                const [above, here] = [y * step, y * step + stride].map(line => m.lines[line].map(pixel => pixel.map(whole)));
                const out = m.read(OUT + 4 * room * y, 64);
                for (let x = 0; x < 16; x++) {
                    const prediction = losslessPrediction(LOSSLESS_MODES[mode], here[x], above[x + 1], above[x]);
                    yield* zip(out.slice(4 * x), withoutGreen(here[x + 1].map((a, i) => a.sub(prediction[i]))));
                }
                alphas.push(...here.slice(1).map(pixel => pixel[3]));
            }
            yield [m.returned, oneIf(And(alphas.map(x => x.eq(255))))];
        }
    });

proof("ANY_COLORS", pairs([...range(1, 10), 12, 16, 17], [1, 2]), function* lossless_green(execute, w, h) {
    // The pixels or the room for the results can end first.
    const stride = w + 3, more = h > 1 ? w + 3 : 0;
    const prepare = m => {
        m.rows = many(h, y => samples(m, `p${y}_`, IN + 4 * stride * y, 4 * w));
        return [IN, stride * (h - 1) + w + more, stride, w, OUT, w * h];
    };
    for (const m of execute(prepare)) {
        for (const [y, row] of m.rows.entries()) yield* zip(m.read(OUT + 4 * w * y, 4 * w), fours(row.map(whole)).flatMap(withoutGreen));
        yield [m.returned, oneIf(And(m.rows.flatMap(row => every(row, 3, 4)).map(x => x.eq(255))))];
    }
});

// How many pixels equal those which are this far before them, up to most
proof("ANY_COLORS", pairs([1, 3, 4, 9], [1, 2, 4, 5, 8, 11]),
    relies("vp8l-any.c", "const unsigned most = n - i < LENGTH_MAX ? n - i : LENGTH_MAX, length = 4 + equal_pixels(p, i + 4, i + 4 - distance, most - 4);"),
    function* lossless_equal(execute, distance, most) {
        const first = 5;
        const prepare = m => {
            // The code compares up to three pixels more, which must not matter.
            m.pixels = samples(m, "p", IN + 4 * first, distance + most + 3, 32);
            return [IN, first + distance, first, most];
        };
        for (const m of execute(prepare)) yield [m.returned, equalOnes(m.pixels, distance, most)];
    });

// The numbers of the symbols follow each other: green, the lengths and the entries of a color cache, then red, blue and alpha. An
// item is 8 times such a number.
const ALPHABET = 256 + 24 + 2 ** 10;
proof("ANY_COLORS", [[]], relies("vp8l-writer.h", "CACHE_BITS = 10,"), function* lossless_items(execute) {
    const prepare = m => [m.unknown("x", 32), OUT];
    for (const m of execute(prepare)) {
        const [blue, green, red, alpha] = parts(m.start.arguments[0]).map(x => ZeroExt(8, x));
        yield* zip(m.read(OUT, 4, 16), [green, ...[red, blue, alpha].map((x, i) => x.add(ALPHABET + 256 * i))].map(x => x.mul(8)));
    }
});

proof("ANY_COLORS", [[]], function* lossless_rest(execute) {
    const prepare = m => [m.unknown("x", 32), m.unknown("prediction", 32)];
    for (const m of execute(prepare)) {
        const [x, prediction] = m.start.arguments.map(x => parts(x).map(whole));
        yield [m.returned, Concat(withoutGreen(x.map((a, i) => a.sub(prediction[i]))).reverse())];
    }
});

// The choice of a mode for a tile looks at every second or fifth row. If all of its pixels are opaque there, the writer looks at the
// others, too. The mode is one of those in lossless_tile.
proof("ANY_COLORS", [[1, 5], [6, 5], [16, 5], [3, 2], [16, 2]], relies("vp8l-any.c", "v.rows, s->careful ? 2 : 5,"), function* lossless_surveyed(execute, rows, step) {
    const stride = 20, seen = range(0, rows, step);
    const prepare = m => {
        m.lines = Object.fromEntries(seen.flatMap(y => [y, y + 1]).map(y => [y, samples(m, `p${y}_`, IN + 4 * stride * y, stride, 32)]));
        m.all = samples(m, "all", MORE, 4, 32);
        m.scratch(OUT, 3); // how good the mode is
        m.scratch(OUT + 4, 4); // its group, and three factors
        return [IN, stride, rows, step, OUT, MORE];
    };
    for (const m of execute(prepare)) {
        yield ULT(m.read(OUT + 3, 1)[0], 6);
        const all = [...m.all];
        for (const y of seen) for (let x = 0; x < 16; x++) all[x % 4] = all[x % 4].and(m.lines[y + 1][4 + x]);
        yield* zip(m.read(MORE, 4, 32), all);
    }
});

/* ---- Reading lossless WebP pictures: RFC 9649, section 4 ---- */

/** Rows of `size` bytes, \`stride\` apart. The code can read some bytes behind each one. */
const rowsAt = (m, name, address, stride, size, count, margin = 16) => many(count, y => samples(m, `${name}${y}_`, address + stride * y, size, 8, { margin }));

/** The bytes behind rows of a result, which the code can change */
function slack(m, address, stride, size, count) {
    for (let y = 0; y < count; y++) m.scratch(address + stride * y + size, stride - size);
}

const NO_CHANGE = 0, NEGATE = 1;
export const ADD_GREEN = 2;

/** What a signed factor of a tile adds to a color: bits 5 to 12 of the product, or bits 8 to 15 of eight times that */
export const shareOf = (factor, color) => Extract(15, 8, SignExt(8, color).mul(Concat(Extract(12, 0, SignExt(8, factor)), BitVecVal(0, 3))));

/** Section 4.2, InverseTransformColor(). Some rows are negated for the predictions, and to others green is added at once. */
export function crossedPixel([blue, green, red, alpha], tile, last) {
    if (tile) {
        const [greenToRed, greenToBlue, redToBlue] = tile;
        red = red.add(shareOf(greenToRed, green));
        blue = blue.add(shareOf(greenToBlue, green)).add(shareOf(redToBlue, red));
    }
    if (last === ADD_GREEN) [blue, red] = [blue, red].map(x => x.add(green));
    return [blue, green, red, alpha].map(x => last === NEGATE ? x.neg() : x);
}

// A decoder that adds parts of green and red gets the same pixels again: crossedPixel() adds `part` of the same factors and
// colors that are subtracted here, and it knows red when it comes to blue.
proof("ANY_COLORS", [[1, 1], [1, 2], [2, 3], [2, 4], [2, 7], [1, 16]], function* lossless_related(execute, rows, cols) {
    const part = (factor, color) => Extract(12, 5, SignExt(8, factor).mul(SignExt(8, color)));
    const factor = BitVec("factor", 8), color = BitVec("color", 8), none = byte(0);
    yield [part(factor, color), crossedPixel([none, color, none, none], [factor, none, none], NO_CHANGE)[2]];
    yield [part(factor, color), crossedPixel([none, color, none, none], [none, factor, none], NO_CHANGE)[0]];
    yield [part(factor, color), crossedPixel([none, none, color, none], [none, none, factor], NO_CHANGE)[0]];
    const distance = cols + 3;
    const prepare = m => {
        m.rows = many(rows, y => samples(m, `p${y}_`, OUT + 4 * distance * y, 4 * cols));
        m.factors = many(3, i => m.unknown(`factor${i}`, 8));
        return [OUT, rows, cols, distance, ...m.factors.map(x => SignExt(24, x))];
    };
    for (const m of execute(prepare)) for (const [y, row] of m.rows.entries()) {
        const [greenRed, greenBlue, redBlue] = m.factors;
        yield* zip(m.read(OUT + 4 * distance * y, 4 * cols), fours(row).flatMap(([blue, green, red, alpha]) =>
            [blue.sub(part(greenBlue, green)).sub(part(redBlue, red)), green, red.sub(part(greenRed, green)), alpha]));
    }
});

// Pixels can come in the order in which the data has them: green, red, blue and alpha. Tiles have 1 << shift pixels.
// A group of 16 can be all zeros. Follow it with the next tile or with a second group of the same tile.
const FIRST_STEPS = [...pairs([2, 10, 14], [false, true]).map(([w, inPlace]) => [w, 0, 2, 0, 2, inPlace]),
    [6, 2, 3, 2, 2], [15, 7, 2, 2, 3], [16, 0, 1, 1, 4], [17, 0, 1, 2, 4, true], [32, 0, 1, 1, 5, true]];
proof("LOSSLESS_COLORS", pairs(FIRST_STEPS, pairs([0, 1], [NO_CHANGE, NEGATE, ADD_GREEN])).map(([[w, y, count, across, shift, inPlace = false], x]) => [w, y, count, across, shift, ...x, inPlace]),
function* lossless_crossed(execute, w, y, count, across, shift, reorder, last, inPlace) {
    const stride = 4 * w + 64, [from, fromStride] = inPlace ? [OUT, stride] : [IN, 100];
    const prepare = m => {
        m.from = rowsAt(m, "x", from, fromStride, 4 * w, count, inPlace ? 64 : 16);
        m.tiles = fours(samples(m, "tile", ABOVE, 64));
        slack(m, OUT, stride, 4 * w, count);
        return [OUT, stride, from, fromStride, w, y, count, ABOVE, across, shift, reorder, last];
    };
    for (const m of execute(prepare)) {
        for (const [i, row] of m.from.entries()) {
            const pixels = fours(row).map(p => reorder ? [p[2], p[0], p[1], p[3]] : p);
            const line = y + i >> shift;
            yield* zip(m.read(OUT + stride * i, 4 * w), pixels.flatMap((p, x) => crossedPixel(p, across ? m.tiles[line * across + (x >> shift)] : null, last)));
        }
    }
});

proof("LOSSLESS_COLORS", [[1, 1], [7, 2], [18, 2]], function* lossless_green_only(execute, w, count) {
    const stride = 4 * w + 64;
    const prepare = m => {
        m.from = rowsAt(m, "x", IN, 40, w, count);
        m.others = many(4, i => i === 1 ? byte(0) : m.unknown(`other${i}`, 8));
        slack(m, OUT, stride, 4 * w, count);
        return [OUT, stride, IN, 40, w, count, Concat(m.others.toReversed())];
    };
    for (const m of execute(prepare)) for (const [i, row] of m.from.entries()) {
        yield* zip(m.read(OUT + stride * i, 4 * w), row.flatMap(green => m.others.with(1, green)));
    }
});

/** Functions which change rows in their place. f has the pixels, and returns the new ones. */
function* changedRows(execute, w, count, more, f) {
    const stride = 4 * w + 64;
    const prepare = m => {
        m.rows = rowsAt(m, "x", OUT, stride, 4 * w, count, stride - 4 * w);
        slack(m, OUT, stride, 4 * w, count);
        return [OUT, stride, w, count, more];
    };
    for (const m of execute(prepare)) for (const [i, row] of m.rows.entries()) yield* zip(m.read(OUT + stride * i, 4 * w), fours(row).flatMap(f));
}

proof("LOSSLESS_COLORS", [[1, 1, 0], [6, 2, 255], [18, 2, 255]], function* lossless_subtracted(execute, w, count, from) {
    yield* changedRows(execute, w, count, from, pixel => pixel.map(x => byte(from).sub(x)));
});

// Section 4.3, AddGreenToBlueAndRed()
proof("LOSSLESS_COLORS", [[1, 1, 0], [6, 2, 1], [18, 2, 0]], function* lossless_green_added(execute, w, count, inverted) {
    yield* changedRows(execute, w, count, inverted, pixel => crossedPixel(inverted ? pixel.map(x => x.not()) : pixel, null, ADD_GREEN));
});

/** Section 4.4: the numbers of the pixels of a row. The first one of a byte is in its lowest bits. */
const numbersOf = (row, w, shift) => many(w, x => {
    const bits = 8 >> shift, low = x % (1 << shift) * bits;
    return Extract(low + bits - 1, low, row[x >> shift]);
});

/** Pictures with up to 256 colors. result: what a color becomes. If there are more than 16, pixels have 16 different ones,
 * unless there is only a single pixel. */
function* lookedUp(execute, shift, w, count, size, result) {
    const stride = size * w + 64, bytes = Math.ceil(w / (1 << shift)), isFew = !shift && w * count > 1;
    const prepare = m => {
        m.palette = many(256, i => m.unknown(`color${i}`, 32));
        m.write(ABOVE, m.palette, 32);
        if (isFew) {
            // Equal groups of 16 numbers go a faster way. Behind the end of a row, they can be anything.
            m.numbers = many(count, y => many(w + upTo(w, 16), x => m.unknown(`x${y}_${x}`, 4)));
            m.numbers.forEach((row, y) => m.write(IN + 60 * y, row.map(x => Concat(BitVecVal(9, 4), x))));
            m.choose = () => random.often(50) ? {} : Object.fromEntries(m.numbers.flat().map(x => [x.name, 5]));
        } else m.numbers = rowsAt(m, "x", IN, 60, bytes, count).map(row => numbersOf(row, w, shift));
        slack(m, OUT, stride, size * w, count);
        return [OUT, stride, IN, 60, w, count, ABOVE, shift];
    };
    for (const m of execute(prepare)) {
        const colors = isFew ? m.palette.slice(9 * 16, 10 * 16) : m.palette.slice(0, 1 << (8 >> shift));
        for (const [i, row] of m.numbers.entries()) yield* zip(m.read(OUT + stride * i, w, 8 * size), row.map(number => result(chosen(number, colors))));
    }
}

proof("LOSSLESS_COLORS", [[0, 1, 1], [0, 5, 2], [0, 18, 2], [1, 5, 2], [1, 18, 1], [2, 6, 2], [2, 17, 1], [3, 9, 2], [3, 20, 1]], function* lossless_palette(execute, shift, w, count) {
    yield* lookedUp(execute, shift, w, count, 4, color => color);
});

proof("LOSSLESS_COLORS", [[0, 1, 2], [0, 8, 1], [0, 32, 1], [0, 34, 2], [1, 18, 2], [2, 17, 2], [3, 20, 2]], function* lossless_levels(execute, shift, w, count) {
    yield* lookedUp(execute, shift, w, count, 1, color => Extract(15, 8, color));
});

proof("LOSSLESS_COLORS", [[1], [16], [37]], function* lossless_kept(execute, w) {
    const prepare = m => {
        m.row = samples(m, "x", OUT, 4 * w, 8, { margin: 64 });
        m.scratch(OUT + w, 3 * w + 64);
        return [OUT, w];
    };
    for (const m of execute(prepare)) yield* zip(m.read(OUT, w), every(m.row, 1, 4));
});

/** Section 4.1: all 14 predictions, from numbers with 32 bits */
export function predictionFor(mode, left, above, corner, right) {
    const average = (a, b) => a.map((x, i) => LShR(x.add(b[i]), 1));
    if (mode === 3) return right;
    if (mode === 4) return corner;
    if (mode === 5) return average(average(left, right), above);
    if (mode === 6) return average(left, corner);
    if (mode === 8) return average(corner, above);
    if (mode === 9) return average(above, right);
    if (mode === 10) return average(average(left, corner), average(above, right));
    if (mode === 0 || mode > 13) return [0, 0, 0, 255].map(word);
    if (mode === 11) {
        // Select(): the estimate left + above - corner is as far away from the left pixel as the one above is from the corner. All
        // distances stay the same if the bytes are inverted, like in the code.
        const [toLeft, toAbove] = [above, left].map(pixel => pixel.map((x, i) => ZeroExt(8, difference(low8(x).not(), low8(corner[i]).not()))));
        const more = [0, 2].map(i => toLeft[i].add(toLeft[i + 1]).sub(toAbove[i].add(toAbove[i + 1])));
        return left.map((x, i) => If(more[0].add(more[1]).lt(0), x, above[i]));
    }
    return losslessPrediction(mode, left, above, corner);
}

/** The prediction for pixel x of a row. The first pixel is predicted from black, the others of the first row from the left one,
 * and the first ones of other rows from the one above. Behind the last pixel of a row, the first one of the next row follows. */
export function predictionAt(mode, x, row, before) {
    if (!before) return x ? row[x - 1] : [0, 0, 0, 255].map(word);
    return x ? predictionFor(mode, row[x - 1], before[x], before[x - 1], before[x + 1] ?? row[0]) : before[0];
}

// All bytes of the data are negated here, and those of the results inverted. Tiles have 1 << shift pixels.
// Mode 11 has another way for equal pixels in whole groups of four, and long formulas below them. z3 needs hours for all ways of such a
// case together, but only minutes in parts.
const PREDICTED = [...range(0, 16).filter(mode => mode !== 11).map(mode => [6, 8, 8, 3, [mode]]),
    ...range(0, 14).filter(mode => mode !== 11).map(mode => [10, 0, 5, 2, [mode, (mode + 3) % 14, mode, mode, 11, mode]]),
    ...inParts(4, [[6, 8, 8, 3, [11]], [10, 0, 5, 2, [11, 0, 11, 11, 11, 11]], [13, 8, 3, 3, [2, 11]]]), ...[11, 13].map(mode => [6, 0, 8, 3, [mode]]),
    // Long rows, short tiles behind a corner that is done already, and waves behind other modes
    ...[0, 2, 3, 4, 5, 8, 9, 10].map(mode => [23, 8, 1, 3, [mode, mode, mode]]), ...[5, 6, 7, 10, 11, 12, 13].map(mode => [12, 8, 4, 3, [3, mode]]), [13, 8, 3, 3, [3, 11]], [13, 8, 3, 3, [2, 13]], [9, 4, 3, 2, [13, 13, 13]],
    [12, 8, 3, 3, [2, 11]], [6, 0, 4, 2, [11, 11]], [6, 4, 4, 2, [11, 11]],
    ...[[3, 11], [5, 13], [9, 7], [10, 3], [3, 6], [9, 12], [5, 1], [10, 2]].flatMap(modes => [[13, 8, 8, 3, modes], [9, 16, 6, 2, [modes[0], ...modes, modes[1], modes[0], modes[0]]]])];
proof("LOSSLESS_ROWS", PREDICTED, function* lossless_predicted(execute, w, y, count, shift, modes) {
    const stride = 4 * w + 64, across = Math.ceil(w / (1 << shift));
    const prepare = m => {
        m.above = y ? fours(samples(m, "above", OUT, 4 * w)) : null;
        if (!y) { // The code looks at the row above, but nothing depends on it.
            m.margin(OUT, 4 * w);
            m.scratch(OUT, 4 * w);
        }
        m.rows = many(count, i => fours(samples(m, `x${i}_`, OUT + stride * (1 + i), 4 * w)));
        // Eight rows of whole groups of four pixels are computed in any case. Some code looks at whether all of these are the
        // same as others, so those behind the picture can be anything, too.
        for (let i = y ? 0 : 1; i <= 8; i++) {
            const size = i > count ? 0 : 4 * w;
            samples(m, `behind${i}_`, OUT + stride * i + size, 4 * (w + upTo(w, 4)) - size);
        }
        for (let i = 0; i <= 8; i++) {
            const size = i > count ? 0 : 4 * w;
            // With NEARER, the code chooses a shorter way if some pixels are zero, and these can be among them. Then any value has to be right.
            if (modes.includes(11)) samples(m, `behind${i}_`, OUT + stride * i + size, stride - size);
            else m.margin(OUT + stride * i + size, stride - size);
            m.scratch(OUT + stride * i + size, stride - size);
        }
        m.write(ABOVE + (y >> shift) * across, modes); // for the first of these rows
        return [OUT, stride, w, y, count, ABOVE, across, shift];
    };
    for (const m of execute(prepare)) {
        const pixelsOf = row => fours(row.map(x => whole(x.not())));
        const out = many(count, i => m.read(OUT + stride * (1 + i), 4 * w)), done = out.map(pixelsOf);
        for (let i = 0; i < count; i++) {
            const before = i ? done[i - 1] : m.above?.map(p => p.map(x => whole(x.not())));
            for (let x = 0; x < w; x++) {
                const prediction = predictionAt(modes[(i >> shift) * across + (x >> shift)] & 15, x, done[i], before);
                yield* zip(out[i].slice(4 * x, 4 * x + 4), prediction.map((p, k) => low8(p).sub(m.rows[i][x][k]).not()));
            }
        }
    }
});

// The WebP container specification, "Alpha": like the first bytes of a picture and of a row, those behind them can be
// differences to the left one, to the one above, or to left + above - corner, limited to a byte. 16 rows are computed
// together if there are enough of them. In front of the first row are zeros.
proof("ALPHA_PLANES", [[0, 5, 2, 0], ...pairs([1, 2, 3], [[1, 2, 0], [16, 2, 1], [21, 3, 0], [39, 1, 0], [28, 5, 0]]).map(x => x.flat()), [3, 2, 2, 0], [3, 1, 4, 0], [3, 1, 10, 0], [3, 33, 5, 1], [3, 32, 16, 0], [3, 49, 6, 0]],
    relies("alpha-reader.c", "levels[i] = 0;"),
    function* alpha_filter(execute, filter, w, count, first) {
        const prepare = m => {
            m.above = first ? Array(w).fill(byte(0)) : samples(m, "above", OUT, w);
            if (first) m.write(OUT, m.above);
            m.rows = many(count, i => samples(m, `x${i}_`, OUT + w * (1 + i), w));
            m.margin(OUT + w * (1 + count), w * (16 - count));
            m.scratch(OUT + w * (1 + count), w * (16 - count));
            return [filter, OUT, w, count, first];
        };
        for (const m of execute(prepare)) {
            const rows = [m.above, ...m.rows.map((_, i) => m.read(OUT + w * (1 + i), w))];
            for (let i = 0; i < count; i++) {
                const [above, row] = [rows[i], rows[i + 1]];
                yield* row.map((result, x) => {
                    const left = row[x - 1], isLeft = filter === 1 || filter === 2 && first && !i;
                    const near = !filter ? byte(0) : !x || !isLeft && filter === 2 ? above[x] : isLeft ? left : pixel(whole(left).add(whole(above[x])).sub(whole(above[x - 1])));
                    return [result, m.rows[i][x].add(near)];
                });
            }
        }
    });

// Section 5.2.2: a copy can reach into its own pixels. Up to 31 bytes behind it can change.
proof("LOSSLESS_SYMBOLS", [...range(1, 16).map(distance => [distance, 40]), [3, 5], [16, 33], [40, 64], [100, 7]], function* lossless_repeated(execute, distance, count) {
    const first = distance + 1;
    const prepare = m => {
        m.pixels = samples(m, "x", OUT, first);
        m.margin(OUT + first, count + 31);
        m.scratch(OUT + first + count, 31);
        return [OUT, first, count, distance];
    };
    for (const m of execute(prepare)) {
        const pixels = [...m.pixels];
        for (let i = 0; i < count; i++) pixels.push(pixels.at(-distance));
        yield* zip(m.read(OUT, first + count), pixels);
    }
});

/** A bit for each of 16 pixels that differs from the one on its left */
proof("LOSSLESS_SYMBOLS", [[0], [1]], function* lossless_changes(execute, green) {
    const size = green ? 1 : 4;
    const prepare = m => {
        m.pixels = samples(m, "x", IN, 17, 8 * size);
        return [IN + size, green];
    };
    for (const m of execute(prepare)) yield [m.returned, whole(bitsOf(many(16, i => m.pixels[i + 1].ne(m.pixels[i]))))];
});

/** B[row][column] of RFC 6386, section 12.3 */
export function subblock(mode, left, corner, above) {
    const A = above, L = left, E = [...left.toReversed(), corner, ...above];
    const two = (x, i) => LShR(x[i].add(x[i + 1]).add(1), 1), three = (x, i) => LShR(x[i].add(x[i + 1].mul(2)).add(x[i + 2]).add(2), 2);
    const B = many(4, () => []);
    // A value and all of its places, or a function of the row and the column for each place
    const put = (value, ...places) => { for (const [row, column] of places) B[row][column] = value; };
    const fill = f => { for (const [row, column] of pairs(range(0, 4), range(0, 4))) B[row][column] = f(row, column); };
    if (mode === "DC") {
        const mean = LShR(Sum([...A.slice(0, 4), ...L]).add(4), 3);
        fill(() => mean);
    } else if (mode === "TM") {
        fill((row, column) => whole(pixel(L[row].add(A[column]).sub(corner))));
    } else if (mode === "VE") {
        fill((_, column) => three([corner, ...A], column));
    } else if (mode === "HE") {
        fill(row => three([corner, ...L, L[3]], row));
    } else if (mode === "LD") {
        fill((row, column) => three([...A, A[7]], row + column));
    } else if (mode === "RD") {
        fill((row, column) => three(E, 3 - row + column));
    } else if (mode === "VR") {
        put(three(E, 1), [3, 0]); put(three(E, 2), [2, 0]); put(three(E, 3), [3, 1], [1, 0]);
        put(two(E, 4), [2, 1], [0, 0]); put(three(E, 4), [3, 2], [1, 1]); put(two(E, 5), [2, 2], [0, 1]);
        put(three(E, 5), [3, 3], [1, 2]); put(two(E, 6), [2, 3], [0, 2]); put(three(E, 6), [1, 3]); put(two(E, 7), [0, 3]);
    } else if (mode === "VL") {
        put(two(A, 0), [0, 0]); put(three(A, 0), [1, 0]); put(two(A, 1), [2, 0], [0, 1]);
        put(three(A, 1), [1, 1], [3, 0]); put(two(A, 2), [2, 1], [0, 2]); put(three(A, 2), [3, 1], [1, 2]);
        put(two(A, 3), [2, 2], [0, 3]); put(three(A, 3), [3, 2], [1, 3]); put(three(A, 4), [2, 3]); put(three(A, 5), [3, 3]);
    } else if (mode === "HD") {
        put(two(E, 0), [3, 0]); put(three(E, 0), [3, 1]); put(two(E, 1), [2, 0], [3, 2]); put(three(E, 1), [2, 1], [3, 3]);
        put(two(E, 2), [2, 2], [1, 0]); put(three(E, 2), [2, 3], [1, 1]); put(two(E, 3), [1, 2], [0, 0]);
        put(three(E, 3), [1, 3], [0, 1]); put(three(E, 4), [0, 2]); put(three(E, 5), [0, 3]);
    } else if (mode === "HU") {
        put(two(L, 0), [0, 0]); put(three(L, 0), [0, 1]); put(two(L, 1), [0, 2], [1, 0]); put(three(L, 1), [0, 3], [1, 1]);
        put(two(L, 2), [1, 2], [2, 0]); put(three([...L, L[3]], 2), [1, 3], [2, 1]);
        put(L[3], [2, 2], [2, 3], [3, 0], [3, 1], [3, 2], [3, 3]);
    }
    return B;
}

export const MODES = ["DC", "TM", "VE", "HE", "RD", "VR", "LD", "VL", "HD", "HU"];

/** The samples around block k of a macroblock, from those around the macroblock and from what is drawn so far. The four behind
 * the row above belong to all rows of blocks (12.3). */
export function neighbours(above, right, left, corner, inside, k) {
    const x = 4 * (k % 4), y = k - k % 4;
    const up = column => column >= 16 ? right[column - 16] : y ? inside(column, y - 1) : above[column], side = row => x ? inside(x - 1, row) : left[row];
    return { above: many(8, i => up(x + i)), left: many(4, i => side(y + i)), corner: y ? side(y - 1) : x ? above[x - 1] : corner };
}

/** The same 13 samples in the order that the code uses. Both ends are repeated. */
const inOrder = ({ above, left, corner }) => [left[3], ...left.toReversed(), corner, ...above, above[7], above[7]];

/** One pass of the inverse transform, section 14.4. There, one factor is 35468 / 65536, which is too large for 16 bits and a
 * sign. */
function inverse(x) {
    const a = x[0].add(x[2]), b = x[0].sub(x[2]);
    const c = x[1].mul(17734).shr(15).sub(x[3].add(x[3].mul(20091).shr(16)));
    const d = x[1].add(x[1].mul(20091).shr(16)).add(x[3].mul(17734).shr(15));
    return [a.add(d), b.add(c), b.sub(c), a.sub(d)];
}

/** The first pass of the inverse transform, which returns columns. The numbers between the passes are stored with 16 bits, and
 * those of all valid files fit there. */
export const columnsOf = rows => turned(rows).map(column => inverse(column.map(signed)).map(short));

/** The second pass: rows of numbers that are times 8, and 4 for rounding */
export const rowsOf = columns => turned(columns).map(row => inverse(row.with(0, row[0].add(4))));

/** What the coefficients of a block add to its pixels, times 8, and 4 for rounding */
const eighths = rows => rowsOf(columnsOf(rows));

const differences = rows => eighths(rows).map(row => row.map(x => x.shr(3)));

const four = range(0, 4), inBlock = pairs(four, four);

/** Every frame and every placement with the coefficient partitions before the modes.
 * Name the bytes by their addresses for one instance, also used to replay the calls.
 * All accesses must fit one record and select that same byte for every placement. */
function payloadPlaces(m, parts, entry) {
    const id = m.unknown("picture", 5), start = m.unknown("first", 8), end = m.unknown("modes", 9);
    const slot = entry === "first" ? 0 : 13;
    const index = entry === "first" ? word(0) : limited(ZeroExt(27, id), entry === "later" ? 1 : 0, 31);
    const first = limited(ZeroExt(24, start), 0, 248);
    const after = first.add(parts), high = limited(ZeroExt(23, end), 0, 256), modes = If(high.lt(after), after, high);
    const names = [[id, slot], [start, 17], [end, 126]];
    // Supply a replay for each way through the alpha bounds, including
    // a zero end. A fallback example could use different table addresses.
    const ends = [[0, 0, 0], [16, 4, 0], [16, 4, 8], [16, 4, 29], [16, 18, 12], [16, 32, 18], [16, 8, 4], [16, 4, 4]];
    let pick = 0;
    m.choose = () => {
        const chosen = Object.fromEntries(names.map(([x, value]) => [x.name, value]));
        if (entry) [chosen.buffer, chosen.previous, chosen.end] = ends[pick++ % ends.length];
        return chosen;
    };
    const example = names.map(([x, value]) => [x, BitVecVal(value, x.size)]);
    const entries = [], add = (base, size, i, at) => {
        entries.push({ begin: LAST + base + size * i, size, place: ZeroExt(32, at).mul(size).add(LAST + base) });
    };
    // The field offsets and record sizes are checked at compile time in lossy_bytes.
    add(14276, 60, slot, index);
    for (let i = 0; i < parts; i++) add(16208, 120, 17 + i, first.add(i));
    add(16208, 120, 126 + (slot), modes.add(index));
    add(50768, 4, 0, word(0));
    if (entry === "later") {
        const endsAt = ABOVE + 36 - LAST;
        add(endsAt, 4, slot - 1, index.sub(1));
        add(endsAt, 4, slot, index);
    }
    const checks = m.addressesOfParts = [];
    function locate(address, length) {
        if (!isTerm(address) && (address + length <= LAST || address >= LAST + 0x20000)) return address;
        const actual = !isTerm(address) ? BitVecVal(address, 64) : address.size === 32 ? ZeroExt(32, address) : address;
        const value = simplify(substitute(actual, example)).value, name = value === null ? NaN : Number(value);
        const record = entries.find(({ begin, size }) => name >= begin && name + length <= begin + size);
        if (!Number.isSafeInteger(length) || length < 1 || !record) throw new Error("the access does not fit a VP8 record");
        checks.push([actual, record.place.add(name - record.begin)]);
        return name;
    }
    const readBytes = m["fetch"], put = m.put;
    m["fetch"] = function(address, length) { return readBytes.call(this, locate(address, length), length); };
    m.put = function(address, data) { return put.call(this, locate(address, data.length), data); };
    return [entry === "first" ? 0 : index, first, modes];
}

function readyParts(m, parts, lost = 0) {
    m.sizes = many(parts + 1, k => ZeroExt(k ? 8 : 13, m.unknown(`part${k}`, k ? 24 : 19)));
    m.write(IN, m.sizes, 32);
    m.write(IN + 9 * 4, [word(lost)], 32);
    m.scratch(LAST, 0x20000); // v->frames, v->list and v->parts
}

// The mode partition, 3 bytes for each coefficient partition except the last,
// and all partition payloads. Symbolic placements plus three direct runs
// including the ends of both tables. Sizes vary independently over the entire format ranges.
// A missing piece contributes zero to the advertised size, but writing
// stops at that piece. Mode bytes precede the list of coefficient sizes.
const missingPieces = [1, 2, 3, 5].flatMap(n => [n, -n]);
function partsUntil(sizes, lost) {
    const k = Math.abs(lost) - 1, list = 3 * (sizes.length - 2);
    const total = Sum(sizes.with(k, word(0))).add(10 + list);
    const written = k ? Sum(sizes.slice(0, k)).add(10 + list) : word(10);
    return { total, written };
}

const payloadCases = range(0, 4).flatMap(bits => [[bits, 0, 0, 1 << bits], [bits, 13, 17, 126], [bits, 31, 248, 256], [bits, "all"]]);
proof("VP8_BYTES", [...payloadCases, [4, 0, 0, 1], ...missingPieces.map(n => [2, 13, 17, 126, n])],
function* lossy_bytes(execute, bits, index, first, modes, lost) {
    const parts = 1 << (bits & 3);
    const prepare = m => {
        readyParts(m, parts, lost);
        const [i, at, n] = index === "all" ? payloadPlaces(m, parts) : [index, first, modes];
        return [LAST, i, bits, at, n, IN, OUT];
    };
    for (const m of execute(prepare)) {
        yield* m.addressesOfParts ?? [];
        if (lost) {
            const { total, written } = partsUntil(m.sizes, lost);
            const [size, end] = m.read(OUT, 2, 32);
            yield [m.returned, 0];
            yield [size, total];
            yield [end, written];
            continue;
        }
        const total = Sum(m.sizes).add(10 + 3 * (parts - 1));
        yield [m.returned, 1];
        for (const n of m.read(OUT, 2, 32)) yield [n, total];
    }
});


// Both ALPH and VP8 carry a header and independent padding. Check the
// length from lossy_size and the new position after the successful
// appends of lossy_write, including the actual VP8 partitions above.
// Every picture index has its own entry and (except the first) a prior
// one in the buffer. Even an end beyond the alpha buffer is considered.
const withAlpha = range(0, 4).flatMap(bits => ["first", "later"].map(entry => [bits, entry]));
proof("VP8_BYTES", [...withAlpha, [1, 32], [1, 33], ...missingPieces.map(n => [2, "later", n])],
function* lossy_chunks(execute, bits, entry, lost) {
    const parts = 1 << bits;
    const prepare = m => {
        readyParts(m, parts, lost);
        const room = limited(ZeroExt(1, m.unknown("buffer", 31)), 0, 1 << 30);
        m.bounds = [room, m.unknown("previous", 32), m.unknown("end", 32), ZeroExt(1, m.unknown("base", 31))];
        m.write(MORE, m.bounds, 32);
        m.scratch(ABOVE, 512);
        if (typeof entry === "number") {
            m.addressesOfParts = [];
            return [LAST, entry, bits, 17, 126, IN, MORE, ABOVE, IN + 256, OUT];
        }
        const [i, at, n] = payloadPlaces(m, parts, entry);
        return [LAST, i, bits, at, n, IN, MORE, ABOVE, IN + 256, OUT];
    };
    for (const m of execute(prepare)) {
        yield* m.addressesOfParts;
        const [room, before, after, base] = m.bounds;
        const clamp = n => If(ULT(n, room), n, room);
        const start = entry === "first" ? word(0) : clamp(before), stop = typeof entry === "number" ? word(0) : clamp(after);
        const alpha = If(ULT(start, stop), stop.sub(start), word(0));
        const problem = lost && partsUntil(m.sizes, lost);
        const payload = problem ? problem.total : Sum(m.sizes).add(10 + 3 * (parts - 1));
        const chunk = n => n.add(8).add(n.and(1));
        const prior = If(alpha.eq(0), word(0), chunk(alpha));
        const total = chunk(payload).add(prior);
        const written = problem ? prior.add(8).add(problem.written) : total;
        const [used, bytes, end] = m.read(OUT, 3, 32);
        yield [m.returned, lost ? 0 : 1];
        yield [used, alpha];
        yield [bytes, total];
        yield [ZeroExt(32, end), ZeroExt(32, base).add(ZeroExt(32, written))];
    }
});

// Test the actual choice and both exits of write_lossy. The preceding
// frames occupy base bytes. The profile will be appended only once,
// after this and any later frames. Output appends here all succeed.
proof("VP8_BYTES", withAlpha, function* lossy_frame(execute, bits, entry) {
    const parts = 1 << bits, limit = 12582912;
    const prepare = m => {
        readyParts(m, parts);
        const size = name => limited(ZeroExt(1, m.unknown(name, 31)), 0, 1 << 30);
        const base = limited(ZeroExt(8, m.unknown("base", 24)), 44, limit);
        m.bounds = [size("buffer"), m.unknown("previous", 32), m.unknown("end", 32), base,
            m.unknown("profile", 32), size("exact"), ZeroExt(30, m.unknown("flags", 2))];
        m.write(MORE, m.bounds, 32);
        m.write(IN + 256 + 12, [m.unknown("hint", 8)]);
        m.scratch(ABOVE - 32768, 65536);
        const [i, at, n] = payloadPlaces(m, parts, entry);
        const pick = m.choose;
        let run = 0;
        m.choose = () => {
            const values = pick(), k = run++, group = Math.floor(k / 8);
            // Cover the frame and retry branches while keeping the
            // physical records at the placement used by payloadPlaces.
            const position = group % 5;
            values.base = [44, 128, limit - 28, 128, limit - 32][position];
            values.profile = position === 3 ? limit : 0;
            const candidate = Math.floor(group / 5) % 10;
            values.exact = [0, 8, 26, 256, 8, 26, 256, 8, 26, 256][candidate];
            values.flags = candidate < 4 ? 0 : candidate < 7 ? 1 : 2;
            values.hint = (k & 1) << 4;
            for (let j = 0; j <= parts; j++) values["part" + j] = 1 + (k + j) % 12;
            return values;
        };
        return [LAST, i, bits, at, n, IN, MORE, ABOVE - 32768, IN + 256, OUT, entry === "first" ? 0 : 999];
    };
    for (const m of execute(prepare)) {
        yield* m.addressesOfParts;
        const [room, before, after, base, profile, exact, flags] = m.bounds;
        const clip = n => If(UGT(room, n), n, room);
        const low = entry === "first" ? word(0) : clip(before), high = clip(after);
        const alpha = high.sub(low);
        const vp8 = Sum(m.sizes).add(10 + 3 * (parts - 1));
        const padded = n => n.add(8).add(n.and(1));
        const compressed = If(UGE(low, high), padded(vp8), padded(vp8).add(padded(alpha)));
        const takeExact = And(exact.ne(0), Or(flags.ne(0), ULT(exact, compressed)));
        const chosen = If(takeExact, exact, compressed), begin = base.add(24);
        // The writer appends ALPH before VP8. Its cursor at the join
        // is independent of the size and count of the partitions.
        const colorAt = begin.add(If(UGE(low, high), word(0), padded(alpha)));
        const past = If(takeExact, begin.add(exact), colorAt.add(padded(vp8)));
        const fits = n => ULE(ZeroExt(32, n).add(ZeroExt(32, base)).add(ZeroExt(32, profile)), BitVecVal(limit - 24, 64));
        const ok = If(takeExact, fits(exact), fits(compressed));
        const success = m.returned.eq(0);
        const [written, saved, start] = m.read(OUT, 3, 32);
        // The size and write paths form the same partition sum in
        // different orders. Keep all its summands in the equality.
        const clipped = [low, high].filter(n => n.value === null).map(term => ({ term, low: 0, high: 1 << 30 }));
        const lengths = [clipped, [{ term: vp8 }], [{ term: compressed }]];
        yield [m.returned, If(ok, word(0), word(413)), lengths];
        const positions = [clipped, [{ term: vp8 }, { term: colorAt, local: true }], [{ term: compressed }]];
        yield [written, If(success, past, base), positions];
        yield [saved, If(success, chosen, word(0)), lengths];
        yield [start, If(success, begin, word(0))];
    }
});

// Direct calls to the size guard. Two token partitions, their mode
// partition and the low bits of the exact candidate are independent.
const retries = [
    // picture, width, height, start and size of exact chunk, lost piece, short append
    [0, 2, 1, 0, 13, 0, 0], [0, 1, 2, 0, 13, 0, 0], [0, 1, 1, 0, 13, 0, 0],
    [0, 1, 1, 1, 13, 0, 0], [0, 1, 1, 14, 0, 0, 0], [0, 1, 1, 0, 14, 0, 0],
    [0, 1, 1, 0, 0, 1, 0], [0, 1, 1, 0, 0, -3, 0], [0, 1, 1, 0, 13, 0, 1],
    [0, 1, 1, 0, 0, -1, 0], [0, 1, 1, 0, 0, -2, 0], [0, 1, 1, 0, 0, 0, 1],
    [32, 1, 1, 0, 0, 0, 0], [33, 1, 1, 0, 0, 0, 0],
];
proof("VP8_BYTES", retries, function* lossy_retry(execute, i, w, h, at, n, lost, short) {
    const prepare = m => {
        // During the short VP8 write only the ten-byte header can lose a byte.
        const bits = short ? 3 : 8;
        m.sizes = many(3, k => ZeroExt(32 - bits, m.unknown("piece" + k, bits)));
        m.write(IN, m.sizes, 32);
        m.write(IN + 9 * 4, [word(lost)], 32);
        m.write(MORE, [w, h, at, n, short], 32);
        m.hint = m.unknown("hint", 8);
        m.write(IN + 256, [...many(12, () => 0), m.hint, 0]);
        m.scratch(LAST, 0x20000);
        m.scratch(ABOVE - 32768, 65536);
        return [LAST, ABOVE - 32768, i, IN, MORE, IN + 256, OUT];
    };
    for (const m of execute(prepare)) {
        const exact = n > 0 && at + n <= 13, failed = lost !== 0 || short !== 0;
        const alpha = i === 0 ? 16 : 0, vp8 = Sum(m.sizes).add(13);
        const chunk = exact ? word(n) : vp8.add(8 + alpha).add(vp8.and(1));
        const appended = lost ? partsUntil(m.sizes, lost).written.add(alpha + 8) : chunk.sub(short);
        const [end, size, start, flags] = m.read(OUT, 4, 32);
        yield [m.returned, failed ? 413 : 0];
        yield [end, appended.add(68)];
        yield [size, failed ? word(0) : chunk];
        yield [start, failed ? 0 : 68];
        const header = w > 1 || h > 1 ? word(16) : word(0);
        const flag = exact ? ZeroExt(24, m.hint.and(16)) : word(alpha);
        yield [flags, failed ? header : header.or(flag)];
    }
});

proof("LOSSY", [[]], function* lossy_block(execute) {
    const prepare = m => {
        m.values = samples(m, "c", IN, 16, 16);
        m.prediction = samples(m, "p", ABOVE, 16);
        return [IN, ABOVE, OUT];
    };
    const any = signed(BitVec("any", 16));
    yield [any.mul(35468).shr(16), any.mul(17734).shr(15)];
    for (const m of execute(prepare)) {
        // Pairs of rows: 0 and 1, then 2 and 3
        const rows = differences(four.map(y => four.map(x => m.values[8 * (y >> 1) + y % 2 + 2 * x]))), out = m.read(OUT, 16);
        yield* inBlock.map(([y, x]) => [out[4 * x + y], pixel(rows[y][x].add(whole(m.prediction[4 * x + y])))]);
    }
});

/** One pass of the inverse transform for averages, section 14.3 */
function averagePass(x) {
    const a = x[0].add(x[3]), b = x[1].add(x[2]), c = x[1].sub(x[2]), d = x[0].sub(x[3]);
    return [a.add(b), c.add(d), a.sub(b), d.sub(c)];
}

/** Both passes, for numbers with 32 bits: from rows to columns, and from these to rows */
export const averageColumns = rows => turned(rows).map(averagePass);
export const averageRows = columns => turned(columns).map(row => averagePass(row).map(x => x.add(3).shr(3)));

proof("LOSSY", [[]], function* lossy_second(execute) {
    const prepare = m => {
        m.values = samples(m, "c", IN, 16, 16);
        return [IN, OUT];
    };
    for (const m of execute(prepare)) {
        yield* zip(m.read(OUT, 16, 16), averageRows(averageColumns(fours(m.values.map(signed)))).flat().map(low16));
    }
});

/** The mean of what is at the edges of a block, or the middle without any */
const meanOf = edges => edges.length ? LShR(Sum(edges).add(edges.length / 2), Math.log2(edges.length)) : word(128);

/** Rows of a whole macroblock, section 12.2. mode: the average, TrueMotion, or a copy of what is above or to the left. At the
 * edges of a picture there are other numbers, which only the average ignores. */
export function predicted(mode, above, left, corner, hasAbove, hasLeft) {
    const average = meanOf([...hasAbove ? above : [], ...hasLeft ? left : []]);
    return left.map(x => above.map(y => [average, whole(pixel(x.add(y).sub(corner))), y, x][mode]));
}

const flags = (...counts) => counts.reduce((all, count) => all.flatMap(x => range(0, count).map(i => [...x, i])), [[]]);

/** Where the decoder has a sample of a macroblock: 16 blocks of brightness, and behind them four for each color. In a block, the
 * samples of a column are next to each other. */
const placeOf = (plane, column, row) => 16 * ([0, 16, 20][plane] + (row >> 2) * (plane ? 2 : 4) + (column >> 2)) + 4 * (column % 4) + row % 4;

// The memory proofs in native/vp8/samples.c have the same idea of it.
proof("DECODER", [[]], function* lossy_order(execute) {
    for (const m of execute(() => [OUT])) {
        const all = range(0, 3).flatMap(plane => pairs(range(0, plane ? 8 : 16), range(0, plane ? 8 : 16)).map(([row, column]) => placeOf(plane, column, row)));
        yield* zip(m.read(OUT, all.length, 16), all);
    }
});

/** What the decoder keeps of the changes of a block: how much to add to each sample, and then how much to take away, up to 255 */
const partsOf = changes => [1, -1].flatMap(sign => changes.map(x => low8(limited(signed(x).mul(sign), 0, 255))));
/** Changes with up to 14 bits. lossy_changes() needs fewer. */
const changesAt = (m, address, count) => {
    const values = many(count, i => SignExt(2, m.unknown(`change${i}`, 14)));
    m.write(address, range(0, count, 16).flatMap(i => partsOf(values.slice(i, i + 16))));
    return values;
};

// Whole macroblocks. At the edges of a picture, the encoder has 127 or 129 there.
proof("LOSSY", flags(2, 4, 2, 2), function* lossy_large(execute, color, mode, hasAbove, hasLeft) {
    const size = color ? 8 : 16;
    const prepare = m => {
        m.above = samples(m, "above", IN, size);
        m.left = samples(m, "left", ABOVE, size + 1);
        return [IN, ABOVE, OUT, color, hasAbove, hasLeft, mode];
    };
    for (const m of execute(prepare)) {
        const above = m.above.map(whole), [corner, ...left] = m.left.toReversed().map(whole);
        const rows = predicted(mode, above, left, corner, hasAbove, hasLeft), out = m.read(OUT, size * size, 16);
        for (const [y, x] of pairs(range(0, size), range(0, size))) {
            const block = (y >> 2) * (size / 4) + (x >> 2), place = 4 * (x % 4) + y % 4;
            yield [whole(out[16 * block + place]), rows[y][x]];
        }
    }
});

/** The rows of a block for the decoder: 0 and 1 are in pairs, and so are the other two. */
const unpaired = values => four.map(y => four.map(x => values[(y & 2) * 4 + 2 * x + y % 2]));

// The same in the decoder, also if only the first coefficient isn't zero
proof("DECODER", [[0], [1]], function* lossy_decoded(execute, one) {
    const prepare = m => {
        m.write(IN, Array(16).fill(0), 16);
        m.values = samples(m, "c", IN, one ? 1 : 16, 16);
        m.prediction = samples(m, "p", ABOVE, 16);
        return [IN, ABOVE, OUT, one];
    };
    for (const m of execute(prepare)) {
        const rows = differences(unpaired(many(16, i => m.values[i] ?? BitVecVal(0, 16)))), out = m.read(OUT, 16);
        yield* inBlock.map(([y, x]) => [out[4 * x + y], pixel(rows[y][x].add(whole(m.prediction[4 * x + y])))]);
        yield* m.read(IN, 32).map(x => [x, 0]);
    }
});

// The same in the decoder. Here, colors are 16 bytes behind brightness in each structure, where v follows u. lossy_changes() has the changes in the same way. They are zero again afterwards.
proof("DECODER", flags(2, 4, 2, 2, 2), function* lossy_drawn(execute, colors, mode, hasAbove, hasLeft, changed) {
    const prepare = m => {
        m.above = samples(m, "above", IN, 32);
        m.left = samples(m, "left", ABOVE, 32);
        m.corner = samples(m, "corner", MORE, 3);
        m.changes = changed ? changesAt(m, LAST, 16 * 25) : [];
        return [IN, ABOVE, MORE, OUT, changed ? LAST : 0, colors, mode, hasAbove, hasLeft];
    };
    const size = colors ? 8 : 16, [first, count] = colors ? [16, 8] : [0, 16];
    for (const m of execute(prepare)) {
        const out = new Map(m.read(OUT + 16 * first, 16 * count).map((x, i) => [16 * first + i, x]));
        for (const plane of colors ? [1, 2] : [0]) {
            const start = plane && 8 + 8 * plane, [above, left] = [m.above, m.left].map(x => x.slice(start, start + size).map(whole));
            const rows = predicted(mode, above, left, whole(m.corner[plane]), hasAbove, hasLeft);
            for (const [y, x] of pairs(range(0, size), range(0, size))) {
                const place = placeOf(plane, x, y);
                // The first of 25 blocks of changes has the first levels.
                yield [out.get(place), changed ? pixel(rows[y][x].add(signed(m.changes[16 + place]))) : low8(rows[y][x])];
            }
        }
        if (changed) yield* m.read(LAST + 32 * (1 + first), 16 * count, 16).map(x => [x, 0]);
    }
});

// Small predictions: which samples, which mode and which changes each block gets, and where it goes. What becomes of them is
// unknown here, and lossy_small_block() says it.
proof("DECODER", [[]], function* lossy_small(execute) {
    const RIGHT = MORE + 16, SMALL = MORE + 32;
    const prepare = m => {
        const above = samples(m, "above", IN, 32), left = samples(m, "left", ABOVE, 32), corner = samples(m, "corner", MORE, 3)[0], right = samples(m, "right", RIGHT, 4);
        m.around = [above, right, left, corner];
        m.modes = samples(m, "mode", SMALL, 16);
        m.blocks = [];
        m.replaced.draw_block = (edge, mode, change) => {
            const drawn = many(16, i => m.unknown(`drawn${m.blocks.length}_${i}`, 8));
            m.blocks.push({ edge, mode, change, drawn });
            return drawn.flatMap(x => split(x, 1));
        };
        return [IN, ABOVE, MORE, RIGHT, SMALL, OUT, LAST];
    };
    for (const m of execute(prepare)) {
        yield [word(m.blocks.length), word(16)];
        const inside = (column, row) => m.blocks[4 * (row >> 2) + (column >> 2)].drawn[4 * (column % 4) + row % 4];
        for (const [k, { edge, mode, change }] of m.blocks.entries()) {
            yield* zip(edge.map(x => join([x])), inOrder(neighbours(...m.around, inside, k)));
            yield* [[mode, whole(m.modes[k])], [word(change), word(LAST + 2 * 16 * (1 + k))]];
        }
        const out = m.read(OUT, 256);
        yield* pairs(range(0, 16), range(0, 16)).map(([row, column]) => [out[placeOf(0, column, row)], inside(column, row)]);
    }
});

proof("DECODER", MODES.map(mode => [mode]), function* lossy_small_block(execute, mode) {
    const prepare = m => {
        surroundings(m);
        m.changes = changesAt(m, LAST, 16);
        return [IN, MODES.indexOf(mode), LAST, OUT];
    };
    for (const m of execute(prepare)) {
        const block = subblock(mode, m.left.map(whole), whole(m.corner), m.above.map(whole));
        yield* m.read(OUT, 16).map((x, i) => [x, pixel(block[i % 4][i >> 2].add(signed(m.changes[i])))]);
        yield* m.read(LAST, 32).map(x => [x, 0]);
    }
});

// Section 14: levels times their steps, and the inverse transform. What is known about a block takes two bits: 1 if only the
// first level can be something else than zero. Changes beyond 4095 make a pixel 0 or 255, however large they are. Those of a
// single level can be 4096.
proof("DECODER", [[[[0, 2]], 0], [[[0, 1]], 0], [[[3, 2], [5, 1], [11, 1], [14, 2]], 0], [[[1, 1], [15, 2]], 0], [[[2, 2], [16, 1], [23, 2]], 1]],
    function* lossy_changes(execute, kinds, color) {
        const count = color ? 32 : 16;
        const prepare = m => {
            m.known = Object.fromEntries(kinds);
            m.steps = [m.unknown("first", 16), m.unknown("others", 16)];
            m.blocks = many(count, () => Array(16).fill(BitVecVal(0, 16)));
            for (const [i, kind] of kinds) {
                const known = kind === 1 ? samples(m, `c${i}_`, IN + 32 * i, 1, 16) : samples(m, `c${i}_`, IN + 32 * i, 16, 16);
                m.blocks[i].splice(0, known.length, ...known);
            }
            m.write(IN, m.blocks.flat(), 16);
            const found = kinds.reduce((all, [i, kind]) => all | BigInt(kind) << BigInt(2 * i), 0n);
            return [IN, Number(found & 0xffffffffn), Number(found >> 32n), ...m.steps.map(x => ZeroExt(16, x))];
        };
        // The nearest number of 16 bits gives the same pixel as the whole sum, for every prediction.
        const any = BitVec("any", 32), prediction = whole(BitVec("prediction", 8));
        yield [pixel(prediction.add(signed(low16(short(any).shr(3))))), pixel(prediction.add(any.shr(3)))];
        for (const m of execute(prepare)) {
            for (const [i, block] of m.blocks.entries()) {
                const rows = eighths(unpaired(block.map((x, k) => x.mul(m.steps[k ? 1 : 0])))), known = m.known[i];
                const changes = many(16, j => low16((known === 1 ? rows[j % 4][j >> 2] : short(rows[j % 4][j >> 2])).shr(3)));
                yield* zip(m.read(IN + 32 * i, 32), partsOf(changes));
            }
        }
    });

// Section 14.3 in the decoder, for all levels and steps: the first level of each block of brightness. The others stay as they are.
// The levels are zero afterwards, and two bits for each block tell whether it has got something.
proof("DECODER", [[]], function* lossy_firsts(execute) {
    const prepare = m => {
        m.levels = samples(m, "c", IN, 16, 16);
        m.blocks = samples(m, "b", OUT, 256, 16);
        m.steps = [m.unknown("first", 16), m.unknown("others", 16)];
        return [IN, OUT, ...m.steps.map(x => ZeroExt(16, x)), MORE];
    };
    for (const m of execute(prepare)) {
        const rows = unpaired(m.levels.map((x, k) => signed(x.mul(m.steps[k ? 1 : 0]))));
        const firsts = averageRows(averageColumns(rows)).flat().map(low16), out = m.read(OUT, 256, 16);
        yield* out.map((x, i) => [x, i % 16 ? m.blocks[i] : firsts[i / 16]]);
        yield* m.read(IN, 32).map(x => [x, 0]);
        const [used] = m.read(MORE, 1, 32);
        yield* firsts.map((x, i) => [Extract(2 * i + 1, 2 * i, used), If(x.eq(0), BitVecVal(0, 2), BitVecVal(1, 2))]);
    }
});

// The last row and column of a macroblock are above and on the left of the next ones. The corner is what was above its last
// column.
proof("DECODER", [[]], function* lossy_sides(execute) {
    const prepare = m => {
        m.blocks = samples(m, "b", IN, 384);
        m.above = samples(m, "above", ABOVE, 32);
        return [IN, ABOVE, OUT, MORE];
    };
    for (const m of execute(prepare)) {
        for (const [plane, corner] of m.read(MORE, 3).entries()) {
            const n = plane ? 8 : 16, at = plane && 8 + 8 * plane;
            yield [corner, m.above[at + n - 1]];
            yield* zip(m.read(ABOVE + at, n), many(n, x => m.blocks[placeOf(plane, x, n - 1)]));
            yield* zip(m.read(OUT + at, n), many(n, y => m.blocks[placeOf(plane, n - 1, y)]));
        }
    }
});

// Rows become columns. Those of the two colors are side by side.
proof("DECODER", [[0], [1]], function* lossy_turned(execute, color) {
    const n = color ? 8 : 16;
    const prepare = m => {
        m.lines = samples(m, "x", IN, 16 * n);
        return [IN, color];
    };
    for (const m of execute(prepare)) yield* zip(m.read(IN, 16 * n), pairs(range(0, n), range(0, 16)).map(([i, k]) => m.lines[16 * (k % n) + Math.floor(k / n) * n + i]));
});

// Four columns with 16 rows, half of which are somewhere else, and back to a plane
proof("DECODER", [[3, 160], [0, 9]], function* lossy_columns(execute, place, apart) {
    const stride = 19, start = y => place + (y >> 3) * apart + y % 8 * stride;
    const prepare = m => {
        m.rows = many(16, y => samples(m, `x${y}_`, IN + start(y), 4));
        return [IN, OUT, place, apart, stride, MORE];
    };
    for (const m of execute(prepare)) {
        yield* zip(m.read(MORE, 64), turned(m.rows).flat());
        for (const [y, row] of m.rows.entries()) yield* zip(m.read(OUT + start(y), 4), row);
    }
});

/** The limits of the loop filter, sections 15.2, 15.3 and 9.6: for the edges of a macroblock and those inside of it, and for
 * differences between neighbours. The code asks whether differences are at least as large as the last one, and the format
 * whether they are larger than a number that is less by one. The simple filter only has the first two limits. */
export function limitsFor(level, sharpness, simple) {
    level = ZeroExt(2, level);
    let interior = LShR(level, sharpness > 4 ? 2 : sharpness ? 1 : 0);
    if (sharpness) interior = If(UGT(interior, 9 - sharpness), 9 - sharpness, interior);
    interior = If(interior.eq(0), 1, interior);
    const rough = If(UGE(level, 40), byte(2), If(UGE(level, 15), byte(1), byte(0)));
    return [level.add(2).mul(2).add(interior), level.mul(2).add(interior), ...simple ? [byte(255), byte(0)] : [interior, rough.add(1)]];
}

proof("DECODER", [...range(0, 8).map(sharpness => [sharpness, 0]), [0, 1], [5, 1]], function* lossy_limits(execute, sharpness, simple) {
    const prepare = m => {
        m.level = m.unknown("level", 6);
        return [ZeroExt(26, m.level), sharpness, simple, OUT];
    };
    for (const m of execute(prepare)) {
        yield* zip(m.read(OUT, 64), limitsFor(m.level, sharpness, simple).flatMap(limit => Array(16).fill(limit)));
    }
});

/** An interval of the next 16 bits (section 7.3), whose highest 8 are what the range counts at first: its first value, its
 * exact size, by how many places the bits move until this is at least 128, the range then, all moves up to here, and what 1
 * of the range is in these 16 bits. */
function interval(first, exact, moves, unit) {
    const more = range(0, 7).reduce((more, bit) => If(ULT(exact, 128 >> bit), number16(bit + 1), more), number16(0));
    return { first, exact, more, range: exact.shl(more), moves: moves.add(more), unit: LShR(unit, more) };
}

/** The intervals behind a bool: the one for zero and the one for one */
function nextBool({ first, range, moves, unit }, chance) {
    const size = LShR(range.sub(1).mul(ZeroExt(8, chance)), 8).add(1);
    return [interval(first, size, moves, unit), interval(first.add(size.mul(unit)), range.sub(size), moves, unit)].map(x => ({ ...x, size, before: range }));
}

const number16 = x => BitVecVal(x, 16);
const allBits = range => ({ first: number16(0), range, moves: number16(0), unit: number16(256) });

/** Cuts for these intervals, see provenInParts(). Without them, there would be products of products. The code has the size
 * less one, and also powers of two for the moves. */
const cutsAt = (...intervals) => intervals.flatMap(({ size, before, exact, range, more, unit, moves }) => [
    [{ term: size, low: 1, high: before.sub(1) }, { term: size.sub(1) }],
    [{ term: range, low: 128, high: 255, same: exact.shl(more) }, { term: more, low: 0, high: 7, few: true }, { term: number16(1).shl(more) }, { term: LShR(number16(128), more) }],
    [{ term: unit }, { term: moves }],
]);

/** Section 7.3 for the next bits as the decoder has them: 64 bits, whose highest byte is below the range. Is the bool in front
 * of this interval a 1? And what remains behind it */
const isOne = (bits, { size }) => UGE(bits, ZeroExt(48, size).shl(56));
const restOf = (bits, x, bool) => (bool ? bits.sub(ZeroExt(48, x.size).shl(56)) : bits).shl(ZeroExt(48, x.more));

// The decoder in memory: the data, the places of the next byte and of the end, the next bits, and the range
const writeBools = (m, at, end, bits, range) => { m.write(IN, [LAST, at, end], 32); m.write(IN + 16, [bits], 64); m.write(IN + 24, [range, 0], 32); };

// One bool. For any bits, this is wordBool() in native/proofs/Spec/Vp8Places.lean.
proof("DECODER", [[]], function* lossy_bool(execute) {
    const prepare = m => {
        [m.bits, m.range, m.chance] = [m.unknown("bits", 64), Concat(BitVecVal(1, 9), m.unknown("range", 7)), m.unknown("p", 8)];
        writeBools(m, 0, 0, m.bits, ZeroExt(16, m.range));
        return [IN, ZeroExt(24, m.chance)];
    };
    for (const m of execute(prepare)) {
        const [zero, one] = nextBool(allBits(m.range), m.chance), is = isOne(m.bits, zero);
        yield [m.returned, If(is, word(1), word(0))];
        yield [m.read(IN + 16, 1, 64)[0], If(is, restOf(m.bits, one, 1), restOf(m.bits, zero, 0))];
        yield [m.read(IN + 24, 1, 32)[0], ZeroExt(16, If(is, one.range, zero.range))];
    }
});

// The bits behind those that are there. A 1 is behind all of them, at bit `mark`, and so many bytes are left. This is Filled in
// native/proofs/Spec/Vp8Places.lean.
proof("DECODER", [[0, 9], [31, 1], ...range(32, 64).flatMap(mark => range(0, 5).map(left => [mark, left]))], function* lossy_filled(execute, mark, left) {
    const at = 5, prepare = m => {
        const known = 63 - mark;
        m.data = samples(m, "d", LAST + at, 4);
        m.bits = known ? Concat(m.unknown("bits", known), BitVecVal(1n << BigInt(mark), 64 - known)) : BitVecVal(1n << 63n, 64);
        writeBools(m, at, at + left, m.bits, word(200));
        return [IN];
    };
    for (const m of execute(prepare)) {
        // 32 bits at once, or as many bytes as it takes
        const bytes = mark < 32 ? 0 : left >= 4 ? 4 : Math.min(left, Math.ceil((mark - 31) / 8)), moved = BigInt(mark) - 8n * BigInt(bytes);
        const more = bytes ? Concat(BitVecVal(0, 64 - 8 * bytes), ...m.data.slice(0, bytes)) : BitVecVal(0, 64);
        yield [m.read(IN + 16, 1, 64)[0], bytes ? m.bits.sub(BitVecVal(1n << BigInt(mark), 64)).add(more.shl(1).add(1).shl(BitVecVal(moved, 64))) : m.bits];
        yield* zip(m.read(IN + 4, 2, 32), [word(at + bytes), word(at + left)]);
        yield [m.read(IN + 24, 1, 32)[0], word(200)];
    }
});

/** What follows an interval up to the first levels, by the tree of section 13.2, and the four answers about it: 0, 1, -1, and
 * all others. An answer has two halves, and holds from its second one on. The first one has the level, by how many places
 * the bits move, and the next row. That is for the half of the range behind a sign, or it has the range and the context if
 * more questions follow. The last answer has a mark if 16 bits are too few for them. */
function firstLevels(start, [notZero, large], context) {
    const [zero, some] = nextBool(start, notZero), [one, more] = nextBool(some, large);
    const plus = LShR(one.range.add(1), 1), exact = one.unit.ne(0); // The sign is a bool with a chance of 128.
    const sign = (level, half, first) => [half.add(64).shl(5).or((level & 3) << 14).or(one.moves.add(1)), If(exact, first, some.first)];
    const row = If(exact, more.range.sub(128).shl(4).or(more.moves), some.range.sub(128).shl(4).or(some.moves).or(1 << 15));
    const answers = [[zero.range.sub(128).shl(5).or(zero.moves), zero.first], sign(1, plus, one.first), sign(-1, one.range.sub(plus), one.first.add(plus.mul(one.unit))),
        [row.or(context << 11), If(exact, more.first, some.first)]];
    return { zero, some, one, more, exact, answers };
}

/** The same for the levels 2, 3 and 4, and whatever is larger. These have no sign yet. */
function moreLevels(range, [huge, notTwo, notThree]) {
    const [small, large] = nextBool(allBits(range), huge), [two, others] = nextBool(small, notTwo), [three, four] = nextBool(others, notThree), exact = others.unit.ne(0);
    const answers = [[two, 2], [three, 3], [four, 4]].map(([x, level]) => [x.range.sub(128).shl(5).or(level << 13).or(x.moves), x.first]);
    answers.push([If(exact, large.range.sub(128).shl(5).or(large.moves), range.sub(128).shl(5).or(1 << 15)), If(exact, large.first, number16(0))]);
    return { small, large, two, others, three, four, exact, answers };
}

/** Both halves of the four answers for one of eight ranges */
const answersAt = (m, i) => four.map(k => m.read(OUT + 16 * i + 4 * k, 2, 16));

/** Any eight ranges, and any chances of zero in 256 parts */
function rangesAndChances(m, count) {
    m.ranges = many(8, i => Concat(BitVecVal(1, 9), m.unknown(`r${i}`, 7)));
    m.write(IN, m.ranges, 16);
    m.chances = samples(m, "p", ABOVE, count);
}

// The tables for the first levels, for all ranges and chances. In most rows, a block can also end.
proof("DECODER", [[0, 0], [0, 1], [1, 1], [2, 1]], function* lossy_answers(execute, context, canEnd) {
    const prepare = m => {
        rangesAndChances(m, 3);
        return [IN, ABOVE, OUT, context, canEnd];
    };
    for (const m of execute(prepare)) {
        for (const [i, range] of m.ranges.entries()) {
            const start = canEnd ? nextBool(allBits(range), m.chances[0])[1] : allBits(range), before = canEnd ? [start] : [];
            const { zero, some, one, more, answers } = firstLevels(start, m.chances.slice(1), context);
            const cuts = [[[...before, zero], before], [[...before, some, one], [...before, some, one]], [[...before, some, one], [...before, some, one]], [[...before, some, one, more], [...before, some, one]]];
            for (const [found, answer, own] of zip(answersAt(m, i), answers, cuts)) yield* zip(found, answer, own.map(list => cutsAt(...list)));
        }
    }
});

// The tables for larger levels
proof("DECODER", [[]], function* lossy_answers2(execute) {
    const prepare = m => {
        rangesAndChances(m, 6);
        return [IN, ABOVE, OUT];
    };
    for (const m of execute(prepare)) {
        for (const [i, range] of m.ranges.entries()) {
            const { small, large, two, others, three, four, answers } = moreLevels(range, m.chances.slice(3));
            const cuts = [[[small, two], [small]], [[small, others, three], [small, others]], [[small, others, four], [small, others]], [[small, others, large], [small, others]]];
            for (const [found, answer, own] of zip(answersAt(m, i), answers, cuts)) yield* zip(found, answer, own.map(list => cutsAt(...list)));
        }
    }
});

// The tables have rows of 16 bytes. Those of two bands take turns.
proof("DECODER", [[16], [32]], function* lossy_put(execute, distance) {
    const prepare = m => {
        [m.before, m.least, m.low] = [samples(m, "b", OUT, 256), samples(m, "x", IN, 32, 16), samples(m, "y", ABOVE, 32, 16)];
        return [OUT, distance, IN, ABOVE];
    };
    for (const m of execute(prepare)) {
        for (const i of range(0, 8)) {
            for (const k of four) yield* zip(m.read(OUT + distance * i + 4 * k, 2, 16), [m.low[8 * k + i], m.least[8 * k + i]]);
            if (distance > 16) yield* zip(m.read(OUT + distance * i + 16, 16), m.before.slice(distance * i + 16));
        }
    }
});

// The probabilities stand next to the tables.
proof("DECODER", [[]], function* lossy_chances(execute) {
    const prepare = m => {
        m.chances = samples(m, "p", IN, 512);
        return [OUT, IN];
    };
    for (const m of execute(prepare)) yield* zip(m.read(OUT, 512), m.chances);
});

// Section 13.3: the band of each place in a block, and which column and row it is
const BANDS = [0, 1, 2, 3, 6, 4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7], FOUR_ZIGZAG = [0, 1, 4, 8, 5, 2, 3, 6, 9, 12, 13, 10, 7, 11, 14, 15];
/** The rows of a block are in pairs. */
const pairedPlace = place => { const [x, y] = [FOUR_ZIGZAG[place] % 4, FOUR_ZIGZAG[place] >> 2]; return (y & 2) * 4 + 2 * x + y % 2; };

// Only these numbers are different from place to place, so lossy_token() has only some places. The first table has a place of
// its own.
proof("DECODER", [[]], function* lossy_places(execute) {
    for (const m of execute(() => [OUT])) {
        const [large, next] = [8 * 3 * 128 * 16, 256 * 32]; // sizes of the first table, and of those for two bands
        for (const [place, band] of BANDS.entries())
            yield* zip(m.read(OUT + 16 * place, 4, 32), [band, pairedPlace(place), place ? large + ((band - 1) >> 1) * next + (band - 1) % 2 * 16 : 0, band * 3 * 128 * 16].map(x => word(x)));
    }
});

// A bool with the same chance is the first one of four blocks behind each other. While it is 0, its interval begins where the one before did, and has
// this size in the next 32 bits. native/vp8/levels.c compares that with one bool after the other. These are all chances and ranges.
proof("DECODER", range(0, 256).map(chance => [chance]), function* lossy_four_ends(execute, chance) {
    for (const m of execute(() => [OUT, chance])) {
        for (const [i, end] of m.read(OUT, 128, 32).entries()) {
            let [zero, place] = [{ range: number16(128 + i) }, word(24)];
            for (let bool = 0; bool < 4; bool++) {
                if (bool) place = place.sub(ZeroExt(16, zero.more));
                [zero] = nextBool(allBits(zero.range), byte(chance));
            }
            yield [end, ZeroExt(16, zero.size).shl(place)];
        }
    }
});

// They stand behind the rows of the first table.
proof("DECODER", [[]], function* lossy_end_at(execute) {
    const prepare = m => {
        m.range = m.unknown("range", 7);
        m.end = m.unknown("end", 32);
        m.lookUp = (address, count) => {
            m.place = address;
            m.isReal = false; // Only this entry is there.
            return split(m.end, count);
        };
        return [LAST, ZeroExt(25, m.range).shl(4)];
    };
    for (const m of execute(prepare)) {
        yield [m.returned, m.end];
        yield [Extract(31, 0, m.place), ZeroExt(25, m.range).shl(2).add(LAST + 8 * 3 * 128 * 16 + 4 * 256 * 32 + 3 * 128 * 16)];
    }
});

/** The next 16 bits, and what the decoder has if the bits belong to this interval of them */
const highest = bits => Extract(63, 48, bits);
const bitsIn = (bits, { first, moves }) => bits.sub(ZeroExt(48, first).shl(48)).shl(ZeroExt(48, moves));
const isBehind = (bits, x) => UGE(highest(bits), x.first);

// A bool behind others, by the interval that these have led to. For any state behind up to 8 moves, the bool is a 1 if the bits
// aren't less than the first value of its second part, and bitsIn() is what the decoder has then. So it doesn't matter if
// somebody reads one bool after the other, or compares the first values of all these intervals and moves the bits once.
// lossy_token() relies on this for each bool: it has the same intervals from nextBool().
PROOFS.push(...casesOf("DECODER", range(0, 9).map(moves => [moves]), function* lossy_interval(execute, moves) {
    const units = 256 >> moves, wide = x => ZeroExt(16, x), prepare = m => {
        [m.bits, m.first, m.range, m.chance] = [m.unknown("bits", 64), m.unknown("first", 16), Concat(BitVecVal(1, 9), m.unknown("range", 7)), m.unknown("p", 8)];
        // The bits belong to this interval, which ends in front of 65536 or there.
        const inside = m.bits.sub(ZeroExt(48, m.first).shl(48));
        m.assumed = [ULE(wide(m.first).add(wide(m.range).mul(units)), 65536), ULE(m.first, highest(m.bits)), ULT(ZeroExt(16, highest(inside)), wide(m.range).mul(units))];
        writeBools(m, 0, 0, bitsIn(m.bits, { first: m.first, moves: number16(moves) }), wide(m.range));
        return [IN, ZeroExt(24, m.chance)];
    };
    for (const m of execute(prepare)) {
        const [zero, one] = nextBool({ first: m.first, range: m.range, moves: number16(moves), unit: number16(units) }, m.chance), is = UGE(highest(m.bits), one.first);
        const [bits, size] = [m.read(IN + 16, 1, 64)[0], m.read(IN + 24, 1, 32)[0]], cuts = [[{ term: zero.size, low: 1, high: m.range.sub(1) }, { term: zero.size.sub(1) }]];
        yield [m.returned, If(is, word(1), word(0)), cuts];
        for (const [when, x] of [[Not(is), zero], [is, one]]) {
            yield [Or(Not(when), bits.eq(bitsIn(m.bits, x))), BoolVal(true)];
            yield [Or(Not(when), size.eq(wide(x.range))), BoolVal(true)];
            yield [Or(Not(when), ULT(LShR(bits, 56), ZeroExt(32, size))), BoolVal(true)];
            // The new interval is one of the same kind, as long as 16 bits are enough. Its range is never 255.
            yield [And(UGE(x.range, 128), ULE(x.range, 254)), BoolVal(true), cuts];
            yield [Or(Not(when), UGT(x.moves, 8), And(x.unit.eq(LShR(256, x.moves)), ULE(x.first, highest(m.bits)), ULE(wide(x.first).add(wide(x.range).mul(wide(x.unit))), 65536),
                ULT(ZeroExt(16, highest(m.bits.sub(ZeroExt(48, x.first).shl(48)))), wide(x.range).mul(wide(x.unit))))), BoolVal(true), cuts];
        }
    }
}, "lossy_bool"));

/** Cuts for whoever only compares first values and moves the bits. These intervals are parts of a larger one, from the last
 * to the first one. */
const placesOf = (intervals, inOrder) => [...intervals.flatMap(({ size, before, exact, range, more }) => [
    [{ term: size, low: 1, high: before.sub(1) }, { term: size.sub(1) }], [{ term: range, low: 128, high: 255, same: exact.shl(more) }, { term: more, low: 0, high: 7 }],
]), inOrder.map(({ first }, i) => ({ term: first, low: 0, high: i ? inOrder[i - 1].first : 65535 }))];

/** The halves of an interval for a sign, which is a bool with a chance of 128: the first one is the larger one, if they
 * differ. The bits move by one place then. */
function signsOf(x) {
    const plus = LShR(x.range.add(1), 1), minus = x.range.sub(plus);
    return [{ ...x, half: plus, moves: x.moves.add(1) }, { ...x, half: minus, first: x.first.add(plus.mul(x.unit)), moves: x.moves.add(1) }];
}

// One level, if the tables have what the proofs above say. It has to be the one that section 13.2 gives if it's read bool by
// bool, with the same bits and range behind it: these bools are those of lossy_interval(). If 16 bits don't tell the level, or
// if it's above 4, read_huge() has to get the state behind those bools that are known. The proofs of vp8/tokens.h are about
// what it does then.
proof("DECODER", inParts(3, [[1, 0, 0], [0, 0, 2], [1, 1, 5], [1, 2, 15]]), relies("vp8/state.h", "enum { AFTER_ONE = 128, AFTER_LARGE = 192, ROWS = 256 };"),
    ...["Large large[8][3][128];", "Small next[4][ROWS][2];", "Small first[4][128];", "Chances chances[8];"].map(line => relies("vp8/state.h", line)),
    function* lossy_token(execute, canEnd, context, place) {
        const TABLES = LAST, ROW = 50000, CHANCES = 90112, next = 32 * 5;
        const to = OUT + 2 * pairedPlace(place);
        const prepare = m => {
            m.bits = m.unknown("bits", 64);
            const range = Concat(BitVecVal(1, 9), m.unknown("range", 7));
            m.assumed = [ULT(Extract(63, 56, m.bits), low8(range))];
            const chances = many(6, i => m.unknown(`p${i}`, 8)), all = allBits(range), start = canEnd ? nextBool(all, chances[0])[1] : all;
            const first = firstLevels(start, chances.slice(1), context), larger = moreLevels(first.more.range, chances.slice(3));
            Object.assign(m, { intervals: { start, first, larger }, rows: [], huge: null });
            m.write(IN, [m.bits, next], 64);
            m.write(TABLES + ROW + next, first.answers.map(([low, least]) => Concat(least, low)), 32);
            // The row for larger levels depends on the range. This returns what is in it, and remembers which one it was.
            m.lookUp = (address, count) => {
                const offset = Number(simplify(address.parts.at(-1)).value ?? 0);
                m.rows.push(Extract(31, 0, address).sub(offset));
                m.isReal = false; // This row isn't in memory.
                return split(Concat(larger.answers.map(([low, least]) => Concat(least, low)).slice(offset / 4, offset / 4 + 2).reverse()), count);
            };
            m.replaced.read_huge = (state, bits, range, chances, least, level) => {
                m.huge = { bits, range: low16(range), chances, least, level, written: m.unknown("level", 16), after: m.unknown("after", 64), row: m.unknown("row", 32) };
                m.put(level, split(m.huge.written, 2));
                m.put(state + 16, split(m.huge.after, 8));
                return m.huge.row;
            };
            return [IN, TABLES, ROW, place, OUT];
        };
        for (const m of execute(prepare)) {
            const term32 = x => isTerm(x) ? x : word(x);
            const { huge, intervals: { start, first, larger } } = m, { zero, some, one, more, exact } = first, { small, large, two, others, three, four } = larger;
            // Later, the results are unknown, because prove.mjs looks for some without a formula.
            const ends = m.ends ??= m.returned.value === 0n;
            const own = canEnd ? [start] : [], [plus, minus] = signsOf(one);
            const before = placesOf([...own, zero, some, one, more], [more, minus, some, ...own]), all = [...before, ...placesOf([small, large, two, others, three, four], [large, four, others])];
            const [bitsNow, rowNow, end] = m.read(IN, 3, 64), looksTwice = m.rows.length > 0;
            // The bools, by the first values of the intervals. Those for larger levels begin again behind the bools before them.
            const inside = bitsIn(m.bits, more);
            const goesOn = canEnd ? isBehind(m.bits, start) : BoolVal(true), [isSome, isNegative, isMore] = [some, minus, more].map(x => isBehind(m.bits, x));
            const [isLarge, notTwo, isFour] = [large, others, four].map(x => isBehind(inside, x));
            const when = (condition, statement, cuts) => [Or(Not(condition), statement), BoolVal(true), cuts];
            // Which bools are known: the first row tells them up to 1, and the other one whether the level is above 4.
            if (huge || looksTwice) yield [And(goesOn, isSome), BoolVal(true), before];
            if (looksTwice) {
                yield [And(exact, isMore), BoolVal(true), before];
                yield [huge ? Or(Not(larger.exact), isLarge) : And(larger.exact, Not(isLarge)), BoolVal(true), all];
            } else if (huge) yield [Not(exact), BoolVal(true), before];
            else if (!ends) yield [And(goesOn, Or(Not(isSome), And(exact, Not(isMore)))), BoolVal(true), before];
            if (huge) {
                // Each state apart, by the last bool that is known
                const states = [[Not(exact), m.bits, some, 1], ...looksTwice ? [[And(exact, Not(larger.exact)), m.bits, more, 2], [And(exact, larger.exact), inside, large, 5]] : []];
                for (const [known, bits, x, least] of states) {
                    yield when(known, term32(huge.least).eq(least), all);
                    yield when(known, huge.bits.eq(bitsIn(bits, x)), all);
                    yield when(known, huge.range.eq(x.range), all);
                }
                yield [term32(huge.chances), TABLES + CHANCES + 64 * BANDS[place] + 16 * context, before];
                yield [term32(huge.level), to];
                yield [m.read(to, 1, 16)[0], huge.written];
                yield [bitsNow, huge.after];
                yield [rowNow, ZeroExt(32, huge.row)];
            } else {
                // Each level apart: when it is there, the bits and the range behind it, and the first row for that
                const upTo1 = ends ? [[Not(goesOn), m.bits, null, null]] : [
                    [Not(isSome), bitsIn(m.bits, zero), zero.range.sub(128), 0],
                    [And(isSome, Not(isMore), Not(isNegative)), bitsIn(m.bits, plus), plus.half.sub(64).add(128), 1], [And(isSome, Not(isMore), isNegative), bitsIn(m.bits, minus), minus.half.sub(64).add(128), -1],
                ];
                const above1 = (known, x, level) => {
                    const bits = bitsIn(inside, x), [plus, minus] = signsOf(x), least = ZeroExt(48, plus.half).shl(56), isNegative = UGE(bits, least);
                    return [[And(known, Not(isNegative)), bits.shl(1), plus.half.sub(64).add(192), level], [And(known, isNegative), bits.sub(least).shl(1), minus.half.sub(64).add(192), -level]];
                };
                const levels = [...upTo1, ...looksTwice ? [...above1(And(isMore, Not(notTwo)), two, 2), ...above1(And(isMore, notTwo, Not(isFour)), three, 3), ...above1(And(isMore, isFour), four, 4)] : []];
                for (const [known, bits, row, level] of levels) {
                    yield when(known, bitsNow.eq(bits), all);
                    yield when(known, rowNow.eq(row === null ? next : ZeroExt(48, row.shl(5))), all);
                    if (level !== null) yield when(known, m.read(to, 1, 16)[0].eq(BitVecVal(level, 16)), all);
                }
            }
            // The sign of each level from this way as a bool: the range is always below 255 there.
            for (const x of huge || ends ? [] : looksTwice ? [one, two, three, four] : [one]) {
                const bools = nextBool(x, byte(128)), cuts = [...placesOf([...own, some, one, more, small, others, two, three, four], []), [{ term: x.moves }, { term: x.unit }]];
                for (const [half, bool] of zip(signsOf(x), bools)) yield when(ULE(x.range, 254), And(bool.first.eq(half.first), bool.moves.eq(half.moves), bool.range.eq(half.half.shl(1))), cuts);
            }
            // At least 24 bits are loaded behind the first 8. Before a bool, the bits have moved by less than that. For its first
            // interval, `short` says so: read_huge() loads more when it has to.
            const steps = [...own, zero, some, one, more, small, large, two, others, three, four].map(x => [{ term: x.more, low: 0, high: 7 }]);
            const short = (...moves) => And(...moves.map(x => ULT(x, 24)));
            yield [And(short(some.moves), Or(Not(exact), short(more.moves))), BoolVal(true), steps];
            if (looksTwice) yield [Or(Not(exact), Not(larger.exact), short(more.moves.add(others.moves), more.moves.add(large.moves))), BoolVal(true), steps];
            yield [m.returned, If(goesOn, word(1), word(0)), before];
            yield [end, ZeroExt(32, Concat(first.answers[0][1], first.answers[0][0])), before];
            if (canEnd) yield [Extract(31, 16, end), Concat(low8(start.size), byte(0)), cutsAt(start)];
            for (const at of m.rows) yield [Or(Not(goesOn), Not(isSome), Not(isMore), Not(exact), at.eq(ZeroExt(16, more.range).sub(128).shl(4).add(TABLES + 6144 * BANDS[place] + 2048 * context))), BoolVal(true), before];
        }
    });

/** Blue, green and red of ITU-R BT.601 as sums of brightness and both colors, whose usual ranges are 16 to 235 and 16 to 240.
 * They are pairs of a factor and a term each. RFC 6386, section 9.2, has rounded factors for the same colors. */
function videoColor(y, u, v) {
    const [red, green, blue] = ["0.299", "0.587", "0.114"].map(x => Fraction.of(x)), one = Fraction.of(1), zero = Fraction.of(0);
    const light = Fraction.of(255, 219), [moreBlue, moreRed] = [blue, red].map(x => one.sub(x).mul(2).mul(Fraction.of(255, 224)));
    const times = (factor, list) => list.map(([x, term]) => [factor.mul(x), term]);
    return [[zero, moreBlue], [moreRed.mul(red).div(green).neg(), moreBlue.mul(blue).div(green).neg()], [moreRed, zero]].map(([a, b]) =>
        new Real([...times(light, y), ...times(b, u), ...times(a, v)], light.mul(-16).sub(a.add(b).mul(128))));
}

// A sample of a color is in the middle of 2 x 2 pixels. Between them, colors change linearly in both directions, as in
// libwebp. At the edges, the last sample goes on.
proof("DECODER", [...[...range(1, 19), 31, 32, 33, 34, 35, 49].map(w => [w, 16, 5, 0, 0]),
    // The first and the last row of pictures with an even or an odd number of rows, rows behind the end of the ring, and alphas
    [19, 16, 0, 0, 0], [19, 16, 15, 0, 0], [19, 15, 14, 0, 0], [19, 1, 0, 0, 0], [19, 24, 16, 14, 1], [19, 24, 23, 14, 1], [17, 24, 18, 8, 1], [16, 24, 15, 8, 1],
    [33, 16, 6, 0, 1]],
function* lossy_pixels(execute, w, h, y, first, hasAlpha) {
    const STRIDE = 128, U = 2048, V = 2560, wide = Math.ceil(w / 2);
    // The sample for a pixel, and the other one next to it
    const nearTo = (x, count) => [x >> 1, Math.min(Math.max((x >> 1) + (x % 2 ? 1 : -1), 0), count - 1)], [near, far] = nearTo(y, Math.ceil(h / 2));
    const prepare = m => {
        m.margin(IN, V + 512 + STRIDE);
        m.light = samples(m, "y", IN + (y - first) % 16 * STRIDE, w);
        m.colors = [["u", U], ["v", V]].map(([name, plane]) => Object.fromEntries([...new Set([near, far])].map(row =>
            [row, samples(m, `${name}${row}_`, IN + plane + (row - (first >> 1)) % 8 * STRIDE / 2, wide)])));
        m.alphas = hasAlpha ? samples(m, "alpha", MORE, w) : Array(w).fill(byte(255));
        return [IN, w, h, y, first, hasAlpha ? MORE : 0, OUT];
    };
    for (const m of execute(prepare)) {
        const out = m.read(OUT, 4 * w);
        for (let x = 0; x < w; x++) {
            const [at, side] = nearTo(x, wide);
            const [u, v] = m.colors.map(rows => pairs([[near, 3], [far, 1]], [[at, 3], [side, 1]]).map(([[row, a], [column, b]]) => [Fraction.of(a * b, 16), whole(rows[row][column])]));
            yield* zip(out.slice(4 * x), videoColor([[1, whole(m.light[x])]], u, v)).map(([result, exact]) => new Near(result, exact, 0.54));
            yield [out[4 * x + 3], m.alphas[x]];
        }
    }
});

/** What the loop filter does at one place of an edge, section 15. old: four samples on each side, less 128, with any size
 * that has room for calculations. seen: bytes that the code finds out first, and that make the proof simpler. limits: bytes
 * for the edge and for differences between neighbours, and the last one is hev_threshold, plus one. Yields pairs for `seen`,
 * and for the samples behind the filter. */
export function* smoothed(old, [used, rough, change], out, limits, outer) {
    const wide = x => SignExt(old[0].size - 8, x), c = x => limited(x, -128, 127), [edge, interior, threshold] = limits.map(x => ZeroExt(old[0].size - 8, x));
    const [p3, p2, p1, p0, q0, q1, q2, q3] = old, distance = (a, b) => magnitude(a.sub(b));
    const near = [distance(p1, p0), distance(q1, q0)], others = [distance(p3, p2), distance(p2, p1), distance(q3, q2), distance(q2, q1)];
    const fine = And(distance(p0, q0).mul(2).add(distance(p1, q1).shr(1)).le(edge), ...[...near, ...others].map(x => x.le(interior)));
    const hev = Or(near.map(x => x.ge(threshold)));
    yield* [[used, fine], [rough, hev]].map(([x, y]) => [x, If(y, byte(255), byte(0))]);
    yield [change, low8(c(c(p1.sub(q1)).and(outer ? -1 : wide(rough)).add(q0.sub(p0).mul(3)))).and(used)];
    // The numbers for rough edges, and for the others. If one of them isn't 0, the other one is.
    const here = wide(change.and(rough)), there = wide(change.and(rough.not())), a = outer ? here : wide(change), none = BitVecVal(0, old[0].size);
    const down = c(a.add(4)).shr(3), up = c(a.add(3)).shr(3);
    const [x, y, z] = outer ? [27, 18, 9].map(factor => there.mul(factor).add(63).shr(7)) : [none, down.add(1).shr(1).and(wide(rough).not()), none];
    const by = [none, z, y, up.add(x), down.neg().sub(x), y.neg(), z.neg(), none];
    yield* old.map((before, k) => [out[k], low8(c(before.add(by[k]))).xor(128)]);
}

/** The same for 16 places, with lists of bytes for each line and for each part of `seen` */
const smoothedLines = (lines, seen, out, limits, outer) => range(0, 16).flatMap(lane => {
    const at = lists => lists.map(list => list[lane]);
    return [...smoothed(at(lines).map(x => SignExt(8, x.xor(128))), at(seen), at(out), limits, outer)];
});

// The largest limit for the difference at the edge is 2 * 63 + 63 + 4.
const atMost193 = x => If(ULT(x, 193), x, 193);

// One edge: what the compiled code does, step by step. Both kinds of edges have a limit of their own.
proof("DECODER", [[0], [1]], function* lossy_seam(execute, outer) {
    const prepare = m => {
        m.lines = samples(m, "line", IN, 12 * 16);
        const [between, inside, ...others] = samples(m, "limit", MORE, 4), edges = [between, inside].map(atMost193);
        m.limits = [edges[outer ? 0 : 1], ...others];
        m.write(MORE, [...edges, ...others]);
        return [IN, MORE, ABOVE, outer];
    };
    const first = outer ? 0 : 4;
    for (const m of execute(prepare)) {
        const out = m.read(IN, 12 * 16), eight = lines => sixteens(lines.slice(16 * first, 16 * (first + 8)));
        yield* zip(out, m.lines).filter((_, i) => i >> 4 < first || i >> 4 >= first + 8);
        yield* smoothedLines(eight(m.lines), sixteens(m.read(ABOVE, 3 * 16)), eight(out), m.limits, outer);
    }
});

/** The edges of a macroblock with n x n samples in their order, section 15.1: whether it's one to its neighbours, whether it's
 * vertical, and how far it's from the first sample */
export function edges(n, left, above, inside) {
    const inner = vertical => inside ? range(4, n, 4).map(at => ({ outer: 0, vertical, at })) : [];
    return [...left ? [{ outer: 1, vertical: 1, at: 0 }] : [], ...inner(1), ...above ? [{ outer: 1, vertical: 0, at: 0 }] : [], ...inner(0)];
}

// This predicate is also evaluated by vp8_says_room in vp8-placement.h.
// Vp8Placed.lean proves that the reader's arguments pass it.
function roomForRows(pointer, place, color, apart, half, left, above) {
    const stride = half.shl(1), wide = x => ZeroExt(32, x);
    const before = distance => above ? distance.mul(4) : word(left ? 4 : 0);
    // Include every neighbour used by the filter. The last row of the last
    // plane has to fit in the 32-bit address space, including its last byte.
    return And(UGE(half, 16), ULE(half, 16384), ...[place, color, apart].map(x => ULE(x, 1 << 30)),
        UGE(place, before(stride)), UGE(color, place.add(stride.mul(15)).add(16).add(before(half))),
        UGE(apart, half.mul(7).add(8).add(before(half))),
        ULE(wide(pointer).add(wide(color)).add(wide(apart)).add(wide(half).mul(7)).add(8), 2 ** 32));
}

proof("VP8_LAYOUT", pairs([0, 1], [0, 1]), function* lossy_address(execute, left, above) {
    const prepare = m => {
        const args = ["planes", "place", "color", "apart", "half"].map(name => m.unknown(name, 32));
        m.fits = roomForRows(...args, left, above);
        return [...args, left, above];
    };
    for (const m of execute(prepare)) yield [m.returned, oneIf(m.fits)];
});

// VP8_GETS_PLACE for the products supplied by the reader.
proof("VP8_LAYOUT", [[]], function* lossy_offsets(execute) {
    const prepare = m => {
        const args = ["place", "color", "apart", "stride", "row", "plane", "x", "step"].map(name => m.unknown(name, 32));
        const [place, color, apart, stride, row, plane, x, step] = args;
        m.correct = And(place.eq(row.add(x).mul(16)), color.eq(plane.mul(16).add(row.mul(4)).add(x.mul(8))),
            apart.eq(plane.mul(4)), stride.eq(step));
        return args;
    };
    for (const m of execute(prepare)) yield [m.returned, oneIf(m.correct)];
});

/** Name each sample by its address in one layout. For every load or store the compiled address must equal
 *  the address of that same sample in every allowed layout. A whole access has to fit in one row, so its
 *  first address determines all its bytes. The layout used for the names is also an input for replay. */
function placedRows(m, planes, left, above) {
    const pointer = m.unknown("planes", 32), place = m.unknown("place", 32), color = m.unknown("color", 32), apart = m.unknown("apart", 32);
    const step = m.unknown("half", 15), half = ZeroExt(17, step), stride = half.shl(1), wide = x => ZeroExt(32, x);
    const fits = roomForRows(pointer, place, color, apart, half, left, above);
    const names = [[pointer, OUT], [place, planes[0][1] - OUT], [color, planes[1][1] - OUT],
        [apart, planes[2][1] - planes[1][1]], [step, planes[1][2]]];
    m.choose = () => Object.fromEntries(names.map(([x, value]) => [x.name, value]));
    const example = names.map(([x, value]) => [x, BitVecVal(value, x.size)]), rows = new Map();
    for (const [k, [n, first, distance]] of planes.entries()) {
        const start = wide(pointer).add(wide([place, color, color.add(apart)][k])), next = wide(k ? half : stride);
        for (let y = above ? -4 : 0; y < n; y++) {
            const row = start.add(next.mul(y));
            for (let x = left && y >= 0 ? -4 : 0; x < n; x++) {
                const name = first + y * distance + x;
                if (rows.has(name)) throw new Error("two samples have the same name");
                rows.set(name, [row.add(x), n - x]);
            }
        }
    }
    const checks = m.rowAddresses = [];
    function locate(address, length) {
        if (!isTerm(address) && !rows.has(address)) return address; // stack, constants and input blocks
        const actual = !isTerm(address) ? BitVecVal(address, 64) : address.size === 32 ? wide(address) : address;
        const index = simplify(substitute(actual, example)).value;
        const entry = index === null ? undefined : rows.get(Number(index));
        if (!Number.isSafeInteger(length) || length < 1 || !entry || length > entry[1]) throw new Error("the access does not fit a row of samples");
        // Even without any bounds the low word has to match. A Wasm instruction can add an
        // immediate offset after that, so compare the full effective addresses too when the planes fit.
        checks.push([Extract(31, 0, actual), Extract(31, 0, entry[0])], Implies(fits, actual.eq(entry[0])));
        return Number(index);
    }
    // Use the machine's byte reader. In formulas, the bare name fetch is reserved for the network.
    const readBytes = m["fetch"], put = m.put;
    m["fetch"] = function(address, length) { return readBytes.call(this, locate(address, length), length); };
    m.put = function(address, parts) { return put.call(this, locate(address, parts.length), parts); };
    return [pointer, place, color, apart, stride];
}

// All edges of a macroblock. An edge can do anything here: its result is unknown, and only the same samples lead to the same result.
// lossy_seam has what it really does. at: which edges there are, on the left, above, and inside, and whether colors have them.
// The simple filter leaves colors alone. The two concrete distances are also checked directly.
proof("DECODER", pairs(range(0, 16), [40, 1234, "all"]), function* lossy_placed(execute, at, distance) {
    const stride = distance === "all" ? 40 : distance;
    const [left, above, inside, colors] = [1, 2, 4, 8].map(bit => at & bit ? 1 : 0), place = 4 * stride + 4, color = 24 * stride + 6, apart = 13 * stride / 2;
    // Brightness, and the planes of both colors: samples in a row, the first one, and the next row
    const planes = [[16, OUT + place, stride], [8, OUT + color, stride / 2], [8, OUT + color + apart, stride / 2]];
    const addressOf = ([, first, next], y, x) => first + y * next + x;
    const prepare = m => {
        const blocks = samples(m, "b", IN, 24 * 16), results = new Map();
        m.pictures = planes.map((plane, k) => {
            const [n] = plane;
            return new Map([
                ...pairs(range(0, n), range(0, n)).map(([y, x]) => [`${y} ${x}`, blocks[placeOf(k, x, y)]]),
                ...left ? range(0, n).flatMap(y => zip(range(-4, 0).map(x => `${y} ${x}`), samples(m, `left${k}_${y}_`, addressOf(plane, y, -4), 4))) : [],
                ...above ? range(-4, 0).flatMap(y => zip(range(0, n).map(x => `${y} ${x}`), samples(m, `above${k}_${y + 4}_`, addressOf(plane, y, 0), n))) : [],
            ]);
        });
        m.edge = (outer, samples) => {
            const question = [outer, ...samples.map(x => simplify(x))].join(), changed = outer ? 1 : 2;
            if (!results.has(question)) results.set(question, samples.map((x, k) => k < changed || k >= 8 - changed ? x : m.unknown(`edge${results.size}_${k}`, 8)));
            return results.get(question);
        };
        m.limits = [];
        for (const [outer, name] of ["smooth_inner", "smooth_outer"].entries()) m.replaced[name] = (lines, limits) => {
            m.limits.push(limits);
            for (let lane = 0; lane < 16; lane++) {
                const places = many(8, k => lines + 16 * k + lane);
                zip(places, m.edge(outer, places.map(place => m.read(place, 1)[0]))).forEach(([place, x]) => m.write(place, [x]));
            }
        };
        const layout = distance === "all" ? placedRows(m, planes, left, above) : [OUT, place, color, apart, stride];
        return [IN, ...layout, MORE, at];
    };
    for (const m of execute(prepare)) {
        for (const [k, picture] of m.pictures.entries()) {
            const [n] = planes[k], smooth = (outer, places) => {
                for (const eight of places) zip(eight, m.edge(outer, eight.map(place => picture.get(place)))).forEach(([place, x]) => picture.set(place, x));
            };
            if (k && !colors) continue;
            const vertical = x => many(n, y => many(8, k => `${y} ${x + k - 4}`)), horizontal = y => many(n, x => many(8, k => `${y + k - 4} ${x}`));
            for (const edge of edges(n, left, above, inside)) smooth(edge.outer, (edge.vertical ? vertical : horizontal)(edge.at));
        }
        for (const [k, picture] of m.pictures.entries()) yield* [...picture].map(([place, x]) => [m.read(addressOf(planes[k], ...place.split(" ").map(Number)), 1)[0], x]);
        yield* m.rowAddresses ?? [];
        yield* m.limits.map(address => [word(address), word(MORE)]);
    }
});

/* ---- Writing lossy WebP ---- */

/** The 13 pixels around a block */
function surroundings(m) {
    m.left = samples(m, "left", IN, 4);
    m.above = samples(m, "above", IN, 8);
    m.corner = m.unknown("corner", 8);
    m.write(IN, inOrder(m));
}

/** The prediction from them, for the bytes of a block */
function predictionOf(m, mode) {
    const block = subblock(mode, m.left.map(whole), whole(m.corner), m.above.map(whole));
    return many(16, i => low8(block[i % 4][i >> 2]));
}

proof("LOSSY", MODES.map(mode => [mode]), function* lossy_prediction(execute, mode) {
    const prepare = m => {
        surroundings(m);
        return [IN, OUT, MODES.indexOf(mode)];
    };
    for (const m of execute(prepare)) yield* zip(m.read(OUT, 16), predictionOf(m, mode));
});

const smaller = (a, b) => If(a.lt(b), a, b);

/** The sum of squared differences between samples */
const squares = (a, b) => Sum(zip(a, b).map(([x, y]) => {
    const distance = whole(x).sub(whole(y));
    return distance.mul(distance);
}));

/** The same, but differences above 127 count like that */
const limitedSquares = (a, b) => Sum(zip(a, b.map(y => lowest(y, 8))).map(([x, y]) => {
    // One of both is zero, and the other one is the distance.
    const limited = extended(LANES.min_u(LANES.sub_sat_u(x, y).or(LANES.sub_sat_u(y, x)), byte(127)), 32);
    return limited.mul(limited);
}));

// The predictions of a small block, and the smallest of their scores: the error with a price for each mode. The four lowest bits
// of a score are the mode. The encoder estimates what the modes with the smallest ones cost, and takes any of them.
proof("LOSSY", [[]], KEEP_LIMITS, function* lossy_submode(execute) {
    const prepare = m => {
        surroundings(m);
        m.source = samples(m, "s", ABOVE, 16);
        m.prices = MODES.map((_, mode) => ZeroExt(4, Concat(m.unknown(`price${mode}`, 24), BitVecVal(mode, 4))));
        m.write(MORE, [...m.prices, 1 << 30, 1 << 30], 32);
        return [IN, ABOVE, MORE, OUT];
    };
    for (const m of execute(prepare)) {
        const blocks = MODES.map((_, mode) => usedLater(m.read(OUT + 16 * mode, 16)));
        for (const [i, mode] of MODES.entries()) yield* zip(blocks[i], predictionOf(m, mode).map(whole));
        const costs = blocks.map((block, i) => limitedSquares(m.source, block).shl(4).add(m.prices[i]));
        // The smallest one, in the order of the code: the solver finds it hard to see that others are the same.
        const [a, b, c, d] = four.map(k => every(costs, k, 4).reduce(smaller));
        yield [m.returned, smaller(smaller(a, c), smaller(b, d))];
    }
});

// The errors of the average, TrueMotion, and copies of the pixels above and to the left
proof("LOSSY", [[2], [4]], function* lossy_errors(execute, n) {
    const size = 4 * n, places = pairs(range(0, n * n), range(0, 16)).map(([block, i]) => [4 * Math.floor(block / n) + i % 4, 4 * (block % n) + (i >> 2)]);
    const prepare = m => {
        m.above = samples(m, "above", IN, size);
        m.left = samples(m, "left", ABOVE, size + 1);
        m.source = many(size * size, i => m.unknown(`s${i}`, 8));
        m.write(MORE, m.source.map(x => ZeroExt(8, x)), 16);
        return [IN, ABOVE, MORE, OUT, LAST, n];
    };
    for (const m of execute(prepare)) {
        const [corner, ...left] = m.left.toReversed(), average = meanOf([...m.above, ...left].map(whole));
        const averages = usedLater(m.read(OUT, 8, 16)), motion = usedLater(m.read(OUT + 16, size * size, 16));
        yield* averages.map(x => [x, average]);
        yield* places.map(([y, x], i) => [motion[i], whole(pixel(whole(left[y]).add(whole(m.above[x])).sub(whole(corner))))]);
        const rows = places.map(([y]) => left[y]), columns = places.map(([, x]) => m.above[x]);
        yield* zip(m.read(LAST, 4, 32), [Array(places.length).fill(averages[0]), motion, columns, rows]).map(([result, prediction]) => [result, squares(m.source, prediction)]);
    }
});

// The first one of four modes with the smallest sum. The errors of 256 pixels are below 2^24, and set_scores() makes even
// smaller prices from 16 bits.
proof("LOSSY", [[]], function* lossy_choice(execute) {
    const prepare = m => {
        m.errors = samples(m, "error", IN, 4, 32, { used: 28 });
        m.prices = samples(m, "price", ABOVE, 4, 32, { used: 28 });
        return [IN, ABOVE, OUT];
    };
    for (const m of execute(prepare)) {
        const sums = m.errors.map((x, i) => x.add(m.prices[i])), least = sums.reduce(smaller);
        yield [m.read(OUT, 1, 32)[0], least];
        yield [m.returned, [2, 1, 0].reduce((first, i) => If(sums[i].eq(least), word(i), first), word(3))];
    }
});

/** How much of blue, green and red is in brightness, from 16 to 235, or in the colors Cb and Cr, from 16 to 240 (BT.601), and
 * what is added */
function video(channel) {
    const light = [114, 587, 299].map(x => Fraction.of(x, 1000)), one = Fraction.of(1);
    if (channel === 0) return [light.map(x => x.mul(Fraction.of(219, 255))), 16];
    const own = channel === 1 ? 0 : 2, scale = Fraction.of(224, 255).div(one.sub(light[own]).mul(2));
    return [light.map((x, i) => (i === own ? one : Fraction.of(0)).sub(x).mul(scale)), 128];
}

// The blocks of a macroblock: those of brightness in rows, then half as many in each direction for both colors. Their bytes
// are in columns. All pixels are opaque, or they have been made so. The second
// number is how colors are compared, or 3 for planes.
proof("LOSSY", [[80, 2], [80, 1], [80, 0], [48, 3]],
    relies("vp8/encoder.c", `
    if (!(unseen & UNSEEN_CLEAR) || !s->alpha) {
    const int uneven = import_sharp(b, from, stride, s, 16 * column);`),
    relies("vp8/encoder.c", "const int comparison = comparison_for(s), uneven = import_pixels(b, p, stride, comparison);"),
    relies("vp8/encoder.c", "if (single_color(p, stride)) { import_single(b, p); return 0; } if (comparison == NOT_COMPARED) { import_plain(b, p, stride); return 0; } if (comparison == ONLY_GROUPS) return import_large(b, p, stride); const int uneven = import_rows(b, p, stride);"),
    relies("webp.c", "return vp8_add(l->vp8, bgra, stride, w, h, l->opaque ? NULL : l->plane, moving) ? 0 : 413;"),
    function* lossy_import(execute, stride, comparison) {
        const planar = comparison === 3, prepare = m => {
            if (planar) {
                m.planes = [["y", IN, stride, 16], ["u", ABOVE, stride / 2, 8], ["v", MORE, stride / 2, 8]].map(([name, start, row, size]) =>
                    many(size, y => samples(m, `${name}${y}_`, start + y * row, size)));
                return [IN, stride, OUT, ABOVE, MORE];
            }
            m.rows = many(16, y => samples(m, `x${y}_`, IN + y * stride, 64));
            m.rows.forEach((row, y) => m.write(IN + y * stride, row.map((x, i) => i % 4 === 3 ? byte(255) : x)));
            return [IN, stride, OUT, 0, comparison];
        };
        for (const m of execute(prepare)) {
            yield [m.returned, word(0)];
            const results = zip(m.read(OUT, 384), m.read(OUT + 384, 384, 16)).values();
            for (const [plane, n] of [4, 2, 2].entries()) {
                const [factors, start] = video(plane);
                for (const [block, i] of pairs(range(0, n * n), range(0, 16))) {
                    const y = 4 * Math.floor(block / n) + i % 4, x = 4 * (block % n) + (i >> 2), [result, same] = results.next().value;
                    if (planar) {
                        yield [result, m.planes[plane][y][x]];
                    } else {
                        // One color is for two by two pixels.
                        const cells = plane ? pairs([0, 1], [0, 1]).map(([i, k]) => [2 * y + i, 2 * x + k]) : [[y, x]];
                        const all = cells.flatMap(([row, column]) => factors.map((factor, c) => [factor.div(cells.length), whole(m.rows[row][4 * column + c])]));
                        yield new Near(result, new Real(all, start), 0.5081);
                    }
                    yield [same, ZeroExt(8, result)];
                }
            }
        }
    });

// The same for a macroblock whose pixels are all the same opaque one
proof("LOSSY", [[]], function* lossy_single(execute) {
    for (const m of execute(m => (m.pixel = samples(m, "x", IN, 4), m.write(IN, m.pixel.map((x, i) => (i === 3 ? byte(255) : x))), [IN, OUT]))) {
        const results = zip(m.read(OUT, 384), m.read(OUT + 384, 384, 16));
        for (const [i, [result, same]] of results.entries()) {
            const [factors, start] = video(i < 256 ? 0 : i < 320 ? 1 : 2);
            yield new Near(result, new Real(factors.map((factor, c) => [factor, whole(m.pixel[c])]), start), 0.5081);
            yield [same, ZeroExt(8, result)];
        }
    }
});

/* Sharp colors, see sharp-colors.h. In short: with the square of a value as its light, each group has its plain mean or the mean of its
 * light, whichever has more color, and the brightness of a pixel is the one with which a decoder shows its luminance. lossy_squares(),
 * lossy_tints() and lossy_stronger() are about the first part, with the roots between them, which test/lossy.c goes through one by one. The others are about the second part: what a
 * decoder has at a pixel, whether that's another color, and then gray = sqrt(rest) - m. test/lossy.c compares all of it with plain code.
 * Any brightness gives a right file. */
proof("LOSSY", [[]], function* lossy_squares(execute) {
    for (const m of execute(m => (m.rows = many(2, y => samples(m, `p${y}_`, IN + 80 * y, 16)), [IN, 80, OUT]))) {
        const sums = m.read(OUT, 8, 32);
        for (const [i, group, c] of [[0, 0, 0], [1, 0, 2], [2, 1, 0], [3, 1, 2], [4, 0, 1], [6, 1, 1]]) {
            yield [sums[i], Sum(pairs([0, 1], [0, 1]).map(([y, x]) => whole(m.rows[y][8 * group + 4 * x + c])).map(x => x.mul(x)))];
        }
        yield* [5, 7].map(i => [sums[i], 0]);
    }
});

// Four times a channel is a whole number up to 1020, so it is the sum of four bytes.
proof("LOSSY", [[]], relies("sharp-colors.h", "return stronger_of(tints_from(all_br, all_g, s), light, strength, tied);"), function* lossy_tints(execute) {
    yield* tintsOf(execute, (b, g, r) => [1, 2].map(channel => new Real([b, g, r].map((x, c) => [video(channel)[0][c].div(4), x]), video(channel)[1])));
});

/** Both colors of four groups, from four times each channel. They have to be those that colorsOf() says. */
function* tintsOf(execute, colorsOf) {
    const prepare = m => {
        [m.br, m.g] = [["br", 8], ["g", 4]].map(([name, count]) => many(count, i => Sum(many(4, k => ZeroExt(8, m.unknown(`${name}${i}_${k}`, 8))))));
        m.write(IN, m.br, 16);
        m.write(IN + 16, m.g.flatMap(x => [x, BitVecVal(0, 16)]), 16);
        return [IN, OUT];
    };
    for (const m of execute(prepare)) {
        const out = m.read(OUT, 8, 32);
        for (const i of four) {
            const exact = colorsOf(...[m.br[2 * i], m.g[i], m.br[2 * i + 1]].map(whole));
            for (const plane of [0, 1]) yield new Near(out[4 * plane + i], exact[plane], 0.5081);
        }
    }
}

// The color of a group is always one of the two, the same one for both planes. The third vector can only say that rounding could decide
// if both have a distance of more than 6 levels. test/lossy.c compares which one it is, and where rounding could decide: here, a comparison
// of floats can have any result. Colors come in eighths of a level, and 4 more to round.
proof("LOSSY", [[]], function* lossy_stronger(execute) {
    const prepare = m => {
        m.colors = many(4, k => many(4, i => ZeroExt(21, m.unknown(`color${k}_${i}`, 11))));
        m.colors.forEach((values, k) => m.write(IN + 16 * k, values, 32));
        return [IN, OUT];
    };
    for (const m of execute(prepare)) {
        const out = m.read(OUT, 12, 32), square = x => x.mul(x);
        for (const i of four) {
            const [plain, light] = [0, 2].map(k => m.colors.slice(k, k + 2).map(values => values[i]));
            const is = color => And(...[0, 1].map(plane => out[4 * plane + i].eq(LShR(color[plane], 3))));
            yield Or(is(plain), is(light));
            const apart = Sum([0, 1].map(k => square(light[k].sub(plain[k]))));
            yield Or(out[8 + i].eq(0), And(out[8 + i].eq(-1), apart.gt(64 * 36)));
        }
    }
});

proof("LOSSY", [[]], function* lossy_mixed(execute) {
    const prepare = m => {
        [m.own, m.other] = [IN, ABOVE].map((at, i) => samples(m, "ab"[i], at, 10, 16, { used: 9 }));
        return [IN, ABOVE, OUT];
    };
    for (const m of execute(prepare)) {
        for (const [x, got] of m.read(OUT, 16, 16).entries()) {
            const i = 1 + (x >> 1), beside = x % 2 ? i + 1 : i - 1;
            yield [got, m.own[i].mul(9).add(m.own[beside].mul(3)).add(m.other[i].mul(3)).add(m.other[beside])];
        }
    }
});

/** Four opaque pixels, and both colors that a decoder has there, less 128 and times 16 */
function pixelsAndTints(m) {
    m.pixels = many(4, i => many(3, c => m.unknown(`x${i}_${c}`, 8)));
    m.write(IN, m.pixels.flatMap(x => [...x, byte(255)]));
    m.uv = samples(m, "uv", ABOVE, 8, 16, { used: 13 });
    m.assumed = m.uv.map(x => within(signed(x), -2048, 2047));
    return [IN, ABOVE, OUT];
}

// The weights are those of the usual colors, times 2^15. A mixture has 4 fractional bits.
proof("LOSSY", [[]], function* lossy_other_tint(execute) {
    yield* otherTint(execute, [[14392, -9535, -4857], [-2340, -12052, 14392]]);
});

function* otherTint(execute, tints) {
    for (const m of execute(pixelsAndTints)) {
        for (const [i, result] of m.read(OUT, 4, 32).entries()) {
            const apart = tints.map((weights, plane) =>
                Sum(weights.map((weight, c) => whole(m.pixels[i][c]).mul(weight))).sub(signed(m.uv[2 * i + plane]).mul(1 << 11)));
            yield [result, If(And(...apart.map(x => within(x, -(1 << 15), (1 << 15) - 1))), word(0), word(-1))];
        }
    }
}

// A decoder shows a gray plus these numbers times u and v: for blue, green and red. The light of a color is its square, and the
// parts of the luminance are 9, 92 and 27 of 128. So it's the mean of (gray + a)^2, which is (gray + m)^2 + the mean of a^2 - m^2. The
// rest is what remains of the luminance of the source without the last two.
const LIGHT_PARTS = [9, 92, 27].map(x => Fraction.of(x, 128)), NO_LIMITS = { low: -(2 ** 31), high: 2 ** 31 - 1 };
const SHOWN = [[Fraction.of(1772, 1000), Fraction.of(0)], [Fraction.of(-114 * 1772, 587000), Fraction.of(-299 * 1402, 587000)], [Fraction.of(0), Fraction.of(1402, 1000)]];

// The rest comes times 32 and m times 256, without what is behind their points. The rest is less than 1 from the exact one, or 1.5 for JPEG, and m less than 1 / 100.
proof("LOSSY", [[]], relies("sharp-colors.h", "vec gray = wasm_f32x4_sub(wasm_f32x4_sqrt(wasm_f32x4_pmax(SPLATF(0.f), x.rest)), x.m);"), function* lossy_rest(execute) {
    yield* remainderOf(execute, SHOWN.map(list => list.map(x => x.mul(Fraction.of(255, 224)))));
});

function* remainderOf(execute, shown, most = 1) {
    const partly = f => LIGHT_PARTS.reduce((sum, part, c) => sum.add(part.mul(f(shown[c]))), Fraction.of(0));
    const mean = [0, 1].map(k => partly(x => x[k]));
    const squares = [[0, 0], [0, 1], [1, 1]].map(([i, k]) => partly(x => x[i].mul(x[k])).sub(mean[i].mul(mean[k])).mul(i === k ? 1 : 2));
    for (const m of execute(pixelsAndTints)) {
        const out = m.read(OUT, 8, 32);
        for (const i of four) {
            const [u, v] = [0, 1].map(k => signed(m.uv[2 * i + k])), light = m.pixels[i].map((x, c) => [LIGHT_PARTS[c].mul(32), whole(x).mul(whole(x))]);
            const exact = [...light, ...[u.mul(u), u.mul(v), v.mul(v)].map((x, k) => [squares[k].div(-8), x])];
            yield new Near(out[i], new Real(exact), 32 * most, NO_LIMITS);
            yield new Near(out[4 + i], new Real([u, v].map((x, k) => [mean[k].mul(16), x])), 2.5, NO_LIMITS);
        }
    }
}

// The same for JPEG files, whose brightness and colors have the whole range
proof("MAKE_JPEG", [[]], function* jpeg_tints(execute) {
    yield* tintsOf(execute, (...channels) => differencesOf(...channels.map(x => [[0.25, x]])).slice(1));
});

proof("MAKE_JPEG", [[]], function* jpeg_other_tint(execute) {
    yield* otherTint(execute, [[16384, -10855, -5529], [-2664, -13720, 16384]]);
});

proof("MAKE_JPEG", [[]], relies("sharp-colors.h", "vec gray = wasm_f32x4_sub(wasm_f32x4_sqrt(wasm_f32x4_pmax(SPLATF(0.f), x.rest)), x.m);"), function* jpeg_rest(execute) {
    yield* remainderOf(execute, SHOWN, 1.5);
});

proof("MAKE_JPEG", [[]], function* jpeg_brightness(execute) {
    const prepare = m => {
        m.gray = many(4, i => ZeroExt(13, m.unknown(`gray${i}`, 19)));
        m.write(IN, m.gray, 32);
        return [IN, OUT];
    };
    for (const m of execute(prepare)) {
        for (const [i, result] of m.read(OUT, 4, 32).entries()) yield new Near(result, new Real([[Fraction.of(1, 256), m.gray[i]]]), 0.501, NO_LIMITS);
    }
});

// Below -16, the brightness is less than 3, and also right as soon as it's cut off at 0.
proof("LOSSY", [[]], function* lossy_brightness(execute) {
    const prepare = m => {
        m.gray = many(4, i => ZeroExt(13, m.unknown(`gray${i}`, 19)));
        m.write(IN, m.gray, 32);
        return [IN, OUT];
    };
    for (const m of execute(prepare)) {
        for (const [i, result] of m.read(OUT, 4, 32).entries()) yield new Near(result, new Real([[Fraction.of(219, 255 * 256), m.gray[i]]], Fraction.of(16 * 36, 255)), 1, NO_LIMITS);
    }
});

// What is around each block of a macroblock, section 12.3, and what is around the next macroblocks
proof("LOSSY", [[0], [1]],
    relies("vp8/encoder.c", `
    vec *const near = &NEAR(m, i & 3, i >> 2);
    const vec e = edge_of(near), one =`),
    relies("vp8/encoder.c", `
    put_sides(m, NEAR(m, 3, 0), NEAR(m, 3, 1), NEAR(m, 3, 2), NEAR(m, 3, 3));
    m->left.y[16] = m->above_y[15];
    wasm_v128_store(m->above_y, bottom_row(&NEAR(m, 0, 3)));`),
    function* lossy_edges(execute, last) {
        const prepare = m => {
            m.line = samples(m, "line", IN, last ? 16 : 20);
            m.left = samples(m, "left", ABOVE, 17);
            m.blocks = samples(m, "x", MORE, 256);
            leave(m, "current");
            return [IN, ABOVE, MORE, last, OUT, LAST];
        };
        for (const m of execute(prepare)) {
            // Row -1 is above the macroblock, and column -1 on the left of it. The last one of m.left is the corner.
            const at = (y, x) => x < 0 ? m.left[15 - y] : y < 0 ? m.line[x] : m.blocks[16 * (4 * (y >> 2) + (x >> 2)) + 4 * (x % 4) + y % 4];
            // The pixels to the upper right are always above the whole macroblock. If there is no other one, they repeat its last
            // pixel.
            const right = last ? Array(4).fill(m.line[15]) : m.line.slice(16);
            for (let block = 0; block < 16; block++) {
                const top = 4 * (block >> 2), start = 4 * (block % 4);
                const above = [...four.map(i => at(top - 1, start + i)), ...start < 12 ? four.map(i => at(top - 1, start + 4 + i)) : right];
                const side = four.map(i => at(top + i, start - 1));
                yield* zip(m.read(OUT + 16 * block, 16), [side[3], ...side.toReversed(), at(top - 1, start - 1), ...above, above[7], above[7]]);
            }
            yield* zip(m.read(IN, 16), many(16, x => at(15, x)));
            yield* zip(m.read(LAST, 16), many(16, i => at(15 - i, 15)));
        }
    });

/** The inverse transform of section 14.4 with exact factors, which are sqrt(2) * cos(pi / 8) and sqrt(2) * sin(pi / 8): those
 * of all coefficients for each pixel. Then the opposite. */
function exactTransform() {
    const [c, s] = [1, 3].map(k => root(2).mul(cosine(k, 8))), one = Fraction.of(1);
    const factors = [[one, c, one, s], [one, s, one.neg(), c.neg()], [one, s.neg(), one.neg(), c], [one, c.neg(), one, s.neg()]];
    const rows = inBlock.map(([y, x]) => inBlock.map(([v, h]) => factors[y][v].mul(factors[x][h]).div(8)));
    const inverse = turned(rows).map(column => column.map(x => x.mul(4)));
    checkOpposite(rows, inverse);
    return [rows, inverse];
}

// How large the coefficients of a transform can be, with their two fractional bits, and how far away from the exact ones
const FORWARD_MOST = 8162, FORWARD_APART = 2.08;

// What the inverse transform makes the difference between two blocks from. Rows 0 and 1 are in pairs, and so are the other
// two.
proof("LOSSY", [[]], function* lossy_forward(execute) {
    const [, inverse] = exactTransform();
    const prepare = m => {
        m.source = samples(m, "s", IN, 16);
        m.prediction = samples(m, "p", ABOVE, 16);
        return [IN, ABOVE, OUT];
    };
    for (const m of execute(prepare)) {
        const out = m.read(OUT, 16, 16);
        for (const [v, h] of inBlock) {
            const row = inverse[4 * v + h];
            const exact = [[4, m.source], [-4, m.prediction]].flatMap(([factor, block]) => block.map((x, i) => [row[4 * (i % 4) + (i >> 2)].mul(factor), whole(x)]));
            // The mean is exact, so averages of means only miss what they round themselves.
            yield new Near(out[8 * (v >> 1) + 2 * h + v % 2], new Real(exact), v || h ? FORWARD_APART : 0, { low: -FORWARD_MOST, high: FORWARD_MOST });
        }
    }
});

// What the inverse transform of section 14.3 makes the averages from, and without their fractional bits
proof("LOSSY", [[]], relies("vp8/encoder.c", "dc[i] = wasm_i16x8_extract_lane(c[0], 0);"), function* lossy_averages(execute) {
    const one = turned(four.map(k => averagePass(four.map(i => Fraction.of(i === k ? 1 : 0)))));
    checkOpposite(one, turned(one).map(column => column.map(x => x.div(4))));
    const prepare = m => {
        m.values = samples(m, "c", IN, 16, 16);
        m.assumed = m.values.map(x => within(signed(x), -FORWARD_MOST, FORWARD_MOST));
        return [IN, OUT];
    };
    for (const m of execute(prepare)) {
        const out = m.read(OUT, 16, 16);
        for (const [v, h] of inBlock) {
            // The inverse divides by 8, and twice by 4 less than it is multiplied here.
            const total = Sum(inBlock.map(([y, x]) => signed(m.values[4 * y + x]).mul(one[y][v].mul(one[x][h]).round())));
            yield [signed(out[4 * v + h]), total.add(4).shr(3)];
        }
    }
});

// Section 14.1
const DC_STEPS = [
    4, 5, 6, 7, 8, 9, 10, 10, 11, 12, 13, 14, 15, 16, 17, 17, 18, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 25, 25, 26, 27, 28, 29,
    30, 31, 32, 33, 34, 35, 36, 37, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58,
    59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88,
    89, 91, 93, 95, 96, 98, 100, 101, 102, 104, 106, 108, 110, 112, 114, 116, 118, 122, 124, 126, 128, 130, 132, 134, 136, 138,
    140, 143, 145, 148, 151, 154, 157];
const AC_STEPS = [...range(4, 59), ...range(60, 117, 2), ...range(119, 174, 3), ...range(177, 230, 4), 234, 239, 245, ...range(249, 285, 5)];

/** How many steps a coefficient of this size gets. The inverse of a step has 15 fractional bits. */
const levelOf = (size, inverse, zone) => size.sub(zone).mul(inverse).add(1 << 14).shr(15);

// What remains of the coefficients of a block, for tables with any steps, inverses and dead zones. lossy_steps() says what is
// in the real ones.
proof("LOSSY", [[0], [1]],
    relies("vp8/encoder.c", `
    return reconstruct(wasm_i16x8_mul(l[0], q->step[0]), wasm_i16x8_mul(l[1], q->step[1]), predicted[0], predicted[1]);`),
    relies("vp8/encoder.c", `
    wasm_v128_store(wide, wasm_i16x8_mul(l[0], m->second.step[0]));
    wasm_v128_store(wide + 8, wasm_i16x8_mul(l[1], m->second.step[1]));`),
    function* lossy_quantize(execute, brightness) {
        const prepare = m => {
            // One more bit than FORWARD_MOST, for the averages
            m.values = samples(m, "c", OUT, 16, 16, { used: 15 });
            m.table = ["step", "inverse", "zone", "least"].map(name => many(16, i => ZeroExt(2, m.unknown(`${name}${i}`, 14))));
            m.write(ABOVE, m.table.flat(), 16);
            // Half of the examples only have small coefficients.
            const bits = random.one([4, 15]);
            m.choose = () => Object.fromEntries(many(16, i => [`c${i}`, random.bits(bits)]));
            return [OUT, ABOVE, brightness];
        };
        for (const m of execute(prepare)) {
            const levels = [];
            for (const [value, step, inverse, zone, least, result] of zip(m.values, ...m.table, m.read(OUT, 16, 16))) {
                const size = low16(levelOf(whole(magnitude(value)), whole(inverse), whole(zone))), near = If(value.lt(0), size.neg(), size);
                const level = brightness ? If(magnitude(value).gt(least), near, BitVecVal(0, 16)) : near;
                levels.push(level);
                yield [result, level.mul(step)];
            }
            yield [m.returned, oneIf(Or(levels.map(level => level.ne(0))))];
        }
    });

// Section 13
const SCAN = [0, 1, 4, 8, 5, 2, 3, 6, 9, 12, 13, 10, 7, 11, 14, 15];
/** Rows 0 and 1 can be in pairs, and then the other two. */
const placesOfLevels = paired => SCAN.map(x => paired ? (x & 8) + 2 * (x % 4) + (x >> 2) % 2 : x);

const symbol = (bits, row, vector) => word(0).add(bits).or(word(0).add(row).shl(8)).or(word(0).add(vector).shl(24));

// Section 13.2: the smallest level of each category from 7 on, and how many bits follow
const CATEGORIES = [[7, 2], [11, 3], [19, 4], [35, 5], [67, 11]];

// Section 13: which questions a block answers, with which chances. A symbol has the number of its bits, a row that stands for
// the answers, and the vector of its chances. Each one is for a level, its sign, and whether others follow. For large ones it
// only has the category, and lossy_categories() is about the rest.
proof("LOSSY", [[1, 3, 0], [1, 2, 1], [0, 1, 2], [1, 0, 0], [1, 0, 2]], function* lossy_symbols(execute, paired, kind, context) {
    const first = kind === 0 ? 1 : 0; // The first level is elsewhere.
    const prepare = m => {
        m.levels = many(16, n => n >= first ? ZeroExt(4, m.unknown(`l${n}`, 12)) : BitVecVal(0, 16));
        m.signs = many(16, n => m.unknown(`s${n}`, 1));
        // Many examples have small levels, and zeros at the end.
        const bits = random.one([0, 1, 2, 3, 4, 8, 12]), end = random.some(17);
        m.choose = () => Object.fromEntries(range(first, 16).map(n => [`l${n}`, n < end ? random.bits(bits) : 0]));
        for (const [level, sign, place] of zip(m.levels, m.signs, placesOfLevels(paired))) {
            m.write(IN + 2 * place, [If(sign.eq(1), level.neg(), level)], 16);
        }
        m.scratch(OUT, 4 * (1 + 16 * 5 + 32));
        leave(m, "ending_row");
        m.added = word(0);
        m.replaced.complete_large = () => m.added = whole(m.unknown("added", 7)); // The proofs about memory know that there are at most 64.
        return [IN, OUT, paired, kind, context];
    };
    for (const m of execute(prepare)) {
        const levels = m.levels.map(whole), count = levels.reduce((count, level, n) => If(level.ne(0), word(n + 1), count), word(0)), some = oneIf(count.ne(0));
        const words = m.read(OUT, 17 - first, 32);
        yield [words[0], symbol(1, some.mul(2).add(64 + 4 * context), 192 + 3 * kind)];
        let before = word(context);
        for (const [i, found] of words.slice(1).entries()) {
            const n = first + i, level = levels[n];
            // 1, 2, 4, 5, 5, 6 and 6 questions about a small level, one about the sign, and one about others. The last place
            // needs none.
            let bits = word(1), category = level;
            for (const [k, total] of [4, 6, 7, 7, 8, 8].entries()) bits = If(level.eq(k + 1), word(total - (n === 15 ? 1 : 0)), bits);
            for (const [k, [smallest]] of CATEGORIES.entries()) {
                [bits, category] = [[k === 0 ? 5 : 6, bits], [7 + k, category]].map(([x, y]) => If(UGE(level, smallest), word(x), y));
            }
            const ending = If(count.eq(n + 1), word(n === 15 ? 96 : 32), word(0));
            yield Implies(ULT(word(n), count), found.eq(symbol(bits, category.mul(2).add(If(level.eq(0), 0, whole(m.signs[n]))).add(ending), before.add(3 * (16 * kind + n)))));
            before = If(UGT(level, 2), word(2), level);
        }
        const added = If(Or(levels.map(level => UGE(level, 7))), m.added, word(0));
        yield [m.returned, count.add(1).sub(first ? some : 0).add(added).shl(1).or(some)];
    }
});

const levelsOf = f => Object.fromEntries(many(16, n => [n, f(n)]));

// Section 13.2: after the category of a level come its last bits, then its sign and whether others follow. The other symbols
// stay in their order.
proof("LOSSY", [[1, 0, { 1: 4, 9: 0 }, 12], [0, 0, { 0: 1, 1: 2, 7: 3, 15: 4 }, 15], [1, 0, levelsOf(n => (n + Math.floor(n / 5)) % 5), 15],
    [1, 0, levelsOf(() => 4), 15], [1, 1, { 15: 0 }, 15], [0, 0, { 0: 3, 3: 1 }, 3]],
function* lossy_categories(execute, paired, first, large, last) {
    const prepare = m => {
        m.levels = many(16, n => {
            if (!(n in large)) return ZeroExt(14, m.unknown(`l${n}`, 2));
            const [smallest, more] = CATEGORIES[large[n]];
            return ZeroExt(16 - more, m.unknown(`l${n}`, more)).add(smallest);
        });
        for (const [level, place] of zip(m.levels, placesOfLevels(paired))) m.write(ABOVE + 2 * place, [level], 16);
        // What lossy_symbols() is about, for the levels from the first one on
        m.signs = many(16, n => m.unknown(`s${n}`, 1));
        m.vectors = samples(m, "v", MORE, 16);
        m.symbols = range(first, 16).map(n => Concat(m.vectors[n], byte(0), BitVecVal(n !== last ? 0 : n === 15 ? 3 : 1, 3),
            n in large ? BitVecVal(7 + large[n], 4) : m.unknown(`c${n}`, 4), m.signs[n], m.unknown(`b${n}`, 8)));
        // Something is behind them.
        m.write(IN, [...m.symbols, m.unknown("behind", 32)].slice(0, 16), 32);
        m.scratch(IN + 4 * m.symbols.length, 4 * (16 * 5 + 32 - m.symbols.length));
        return [IN, ABOVE, paired, first];
    };
    for (const m of execute(prepare)) {
        const exact = [];
        for (const [i, old] of m.symbols.entries()) {
            const n = first + i;
            exact.push(old);
            if (!(n in large)) continue;
            const [smallest, more] = CATEGORIES[large[n]], rest = whole(m.levels[n]).sub(smallest);
            if (more < 11) exact.push(symbol(more, rest.add(165 + (1 << more)), 204 + large[n]));
            else exact.push(symbol(4, LShR(rest, 7).add(181), 208), symbol(4, LShR(rest, 3).and(15).add(181), 209), symbol(3, rest.and(7).add(173), 210));
            exact.push(symbol(n === 15 ? 1 : 2, whole(m.signs[n]).add(24 + 2 * (n === 15 ? 2 : n === last ? 1 : 0)), whole(m.vectors[n])));
        }
        yield [m.returned, exact.length - m.symbols.length];
        yield* zip(m.read(IN, exact.length, 32), exact);
    }
});

/** Whether webpPrecision in Lossy.lean allows this level for a coefficient of this size. A strength of 1 has the size `scale`,
 * and the exact strength can be a bit larger or smaller. `first` is the limit for waves of length 1. */
function isRight(size, scale, step, level, waves = 0, first = 0.55) {
    const strength = size / scale, apart = scale === 1 ? 0.5 : FORWARD_APART / scale, limit = level || !waves ? 0.55 : first + 0.08 * (waves - 1);
    const rest = part => (level + part) * step ** 2 / 2 ** 14 + 0.62;
    return strength + apart - level * step <= limit * step + rest(0.55) && level * step - (strength - apart) <= step / 2 + rest(0);
}

/** The inverse and the dead zone for a step, which is a part of it. With them, every coefficient up to this size gets a level
 * that the format has (section 13.2), and that is right. */
function goodNumbers(step, scale, part, most) {
    const half = Fraction.of(1, 2), inverse = Number(Fraction.of(1 << 15, scale * step).add(half).floor()), zone = Number(part.mul(scale * step).add(half).floor());
    const level = size => (size - zone) * inverse + (1 << 14) >> 15;
    for (let first = 0, last; first <= most; first = last + 1) {
        // The sizes from the first to the last one have the same level. If these two are near enough, all between them are.
        const same = level(first);
        last = Math.min(zone + Math.floor(((same + 1 << 15) - (1 << 14) - 1) / inverse), most);
        for (const size of [first, last]) {
            if (!(first <= size && 0 <= same && same <= 2114 && level(size) === same && isRight(size, scale, step, same))) {
                throw new Error(`a coefficient of ${size} gets the level ${same} with a step of ${step}`);
            }
        }
    }
    return [inverse, zone];
}

// The steps of section 14.1 for each index of the waves, and good numbers for them. Means have steps from 15 places before, and
// averages of means from 8. The dead zones are 1/20 for waves of brightness, 3/100 for colors, and nothing for other numbers.
// A wave of brightness has no level up to 0.55 steps, and 0.08 more for each further half wave. With `effort: "small"`, these are
// 0.6 steps for large pictures and animations, and 0.565 for others. For a photo, the index and these places are others, see stepsOf in Lossy.lean.
proof("LOSSY", [0, 1].flatMap(photo => range(0, 128, 16).map(first => [first, photo])), relies("proofs/Spec/Lossy.lean", `
    let limit (t : Term) : Rat := if t.level = 0 && t.waves > 0 then (if small then 0.6 else 0.55) + 0.08 * ((t.waves - 1 : Nat) : Rat) else 0.55
    let rest (t : Term) (part : Rat) : Rat := (t.level.natAbs + part) * t.step ^ 2 / 2 ^ 14 + 0.62
    { below := fun t => limit t * t.step + rest t 0.55
      above := fun t => t.step / 2 + rest t 0 }`), function* lossy_steps(execute, first, photo) {
    const none = Fraction.of(0, 1), twentieth = Fraction.of(1, 20), colors = Fraction.of(3, 100);
    for (const asked of range(first, first + 16)) {
        const index = photo ? Math.min(asked + Math.min(Math.floor(asked / 10), 2), 127) : asked, finer = photo ? Math.max(8, Math.min(15, index - 3)) : 15, second = finer + 1 >> 1;
        const prepare = m => {
            m.scratch(LAST, 1 << 15);
            const costs = m.module.variables.get("submode_cost"); // They have nothing to do with steps.
            m.write(costs.start, Array(costs.size).fill(0));
            return [LAST, asked, photo, OUT];
        };
        const before = (steps, places) => steps[Math.max(index - places, 0)], ac = AC_STEPS[index], light = [[before(DC_STEPS, finer), none], [ac, twentieth]];
        // Averages of averages have no fractional bits, others have two. The step for colors can be a bit smaller.
        const averages = [[2 * before(DC_STEPS, second), none], [Math.max(Math.floor(before(AC_STEPS, second) * 155 / 100), 8), none]];
        const blocks = [[light, 4], [light, 4], [averages, 1], [[[Math.min(before(DC_STEPS, finer), 132), colors], [ac, colors]], 4]];
        // The module calculates with floats.
        const f = Math.fround, leastFrom = (first, allowed) => many(16, k => {
            const v = k >> 3 << 1 | k & 1, waves = v + (k >> 1 & 3), number = waves ? Math.floor(f(4 * ac * f(first + f(f(0.08) * (waves - 1))))) : 0;
            if (!isRight(number, 4, ac, 0, waves, allowed)) throw new Error(`a wave of ${number} has no level with a step of ${ac}`);
            return number;
        });
        const usual = leastFrom(f(0.55), 0.55), [strong, weak] = [0.05, 0.015].map(more => leastFrom(f(f(0.55) + f(more)), 0.6));
        const small = [strong, strong, weak].flatMap(least => [[...blocks[0], least], [...blocks[1], least]]);
        for (const m of execute(prepare)) {
            for (const [kind, [steps, scale, least = kind < 2 ? usual : Array(16).fill(0)]] of [...blocks, ...small].entries()) {
                const rows = steps.map(([step, part]) => [step, ...goodNumbers(step, scale, part, scale === 1 ? 2 * FORWARD_MOST : FORWARD_MOST)]);
                if (kind === 1 || kind > 4 && kind % 2) rows[0] = [0, 0, rows[0][2]]; // code_large() has these averages elsewhere.
                // The step of the average, and 15 times the other one. Then the inverses and the dead zones
                // and what is too weak for a level
                for (const [i, result] of m.read(OUT + 128 * kind, 4, 256).entries()) {
                    const row = i < 3 ? many(16, k => rows[k ? 1 : 0][i]) : least;
                    yield [result, row.map(BigInt).reduceRight((all, x) => all << 16n | x, 0n)];
                }
            }
        }
    }
});

/** The one double-precision expression used by over.h. Keep the operations
 * until the unsigned conversion. Spec.AnimationDouble.biased gives the
 * quotient for any two normal roundings, if d > 0. The caller must also
 * prove that the integer addition fits in a word. */
function readMixture(m) {
    const compute = m.compute;
    m.quotients = [];
    m.compute = function(name, rest) {
        if (name === "f64.const") return { constant: rest[0] };
        if (name === "f64.convert_i32_u") return { integer: term(this.value(rest[0]), 32) };
        if (["f64.div", "f64.mul", "f64.add"].includes(name)) {
            return { op: name, a: this.value(rest[0]), b: this.value(rest[1]) };
        }
        if (name !== "i32.trunc_sat_f64_u") return compute.call(this, name, rest);
        const product = this.value(rest[0]), reciprocal = product.a, plus = product.b;
        if (product.op !== "f64.mul" || reciprocal.op !== "f64.div" || reciprocal.a.constant !== "1" ||
            plus.op !== "f64.add" || plus.a.op !== "f64.add" || plus.a.b.constant !== "0.5")
            throw new Error("the expression needs a different rounding proof");
        const d = reciprocal.b.integer, h = plus.a.a.integer, n = plus.b.integer;
        if (![d, h, n].every(x => isTerm(x) && x.size === 32)) throw new Error("the inputs should be unsigned words");
        m.quotients.push({ d, h, n });
        return UDiv(n.add(h), d);
    };
}

const inChannel = (pixel, shift) => LShR(pixel, shift).and(255);

/** The opaque case never forms a reciprocal. Spec.AnimationDouble.on_opaque
 * proves the two shifts give the rounded quotient of each channel. */
function overOpaque(top, below) {
    const a = LShR(top, 24), b = LShR(below, 24), open = word(255).sub(a);
    let out = word(0xff000000);
    for (const shift of [0, 8, 16]) {
        const x = inChannel(top, shift), y = inChannel(below, shift);
        const biased = x.mul(a).add(y.mul(open)).add(128);
        out = out.or(LShR(biased.add(LShR(biased, 8)), 8).shl(shift));
    }
    return If(a.eq(0), below, If(b.eq(0), top, out));
}

proof("FRAME_COLOR", [[]], function* frame_color(execute) {
    const prepare = m => {
        readMixture(m);
        return [m.top = m.unknown("top", 32), m.below = m.unknown("below", 32)];
    };
    for (const m of execute(prepare)) {
        const a = LShR(m.top, 24), b = LShR(m.below, 24);
        const both = And(a.ne(0), b.ne(0), b.ne(255));
        yield [both, BoolVal(m.quotients.length !== 0)];
        if (!m.quotients.length) {
            yield [m.returned, overOpaque(m.top, m.below)];
            continue;
        }
        // Follow the evaluated arguments, in operand order. Check the
        // identities before division, and the assembly of all three
        // quotients after it. One check of n+h is needed per conversion.
        const open = a.xor(255), rest = b.mul(open), upper = a.mul(255), sum = rest.add(upper);
        yield [open, word(255).sub(a)];
        let out = UDiv(m.quotients[0].d.add(127), 255).shl(24);
        if (m.quotients.length !== 3) throw new Error("three colors need a quotient");
        for (const [i, shift] of [0, 16, 8].entries()) {
            const { d, h, n } = m.quotients[i];
            yield d.ne(0);
            yield UGE(n.add(h), n);
            yield [d, sum];
            yield [h, LShR(sum, 1)];
            yield [n, rest.mul(inChannel(m.below, shift)).add(upper.mul(inChannel(m.top, shift)))];
            out = out.or(UDiv(n.add(h), d).shl(shift));
        }
        yield [m.returned, out];
    }
});


/* draw_each uses one pixel at a time. frame_one proves a pass with an
 * arbitrary result from over, and checks both arguments of that call.
 * For a group, the result can still be arbitrary on translucent pixels.
 * On the two endpoints it is fixed by GifPlaces.over_opaque and by
 * the first return in over.h. Transparent source pixels become zero. */
const faintPixel = p => And(LShR(p, 24).ne(0), LShR(p, 24).ne(255));
const sourcePixel = p => If(LShR(p, 24).eq(0), word(0), p);
const blendedPixel = (p, old, mixed) => If(LShR(p, 24).eq(0), old,
    If(Or(LShR(p, 24).eq(255), LShR(old, 24).eq(0)), p, mixed));

function rowBefore(m, w, input) {
    m.previous = samples(m, "base", OUT, w, 32);
    m.marked = samples(m, "marks", MORE, 4, 16);
    if (input) {
        m.front = samples(m, "front", IN, w, 32);
        m.mixed = many(w, x => m.unknown("over" + x, 32));
    }
}

function* rowAfter(m, column, row) {
    const marks = [...m.marked];
    for (const [x, p] of row.entries()) {
        yield [m.read(OUT + 4 * x, 1, 32)[0], p];
        const i = (column + x) >> 4;
        marks[i] = marks[i].or(If(p.ne(m.previous[x]), BitVecVal(1 << ((column + x) % 16), 16), 0));
    }
    yield* m.read(MORE, marks.length, 16).map((p, i) => [p, marks[i]]);
}

const alignments = range(0, 16);

// Include the empty tail, and two pixels on either side of a mark boundary.
const scalarRuns = pairs(alignments, [0, 1]).flatMap(([column, blend]) => [[0, blend, column], [17, blend, column]]);
proof("FRAME_COLOR", [...scalarRuns, [1, 0, 14, 0], [1, 0, 14, 2], [1, 1, 14, 2]],
function* frame_one(execute, from, blend, column, n = 1) {
    const prepare = m => {
        rowBefore(m, from + n, true);
        m.calls = [];
        m.replaced.over = (front, old) => {
            m.calls.push([term(front, 32), term(old, 32)]);
            return m.mixed[from + m.calls.length - 1];
        };
        return [OUT, IN, from, blend, MORE, column, n];
    };
    for (const m of execute(prepare)) {
        yield BoolVal(m.calls.length === blend * n);
        for (const [i, [p, q]] of m.calls.entries()) {
            yield [p, m.front[from + i]];
            yield [q, m.previous[from + i]];
        }
        const next = many(n, i => blend ? m.mixed[from + i] : sourcePixel(m.front[from + i]));
        yield* rowAfter(m, column, [...m.previous.slice(0, from), ...next]);
        yield [m.returned, n ? oneIf(Or(next.map(faintPixel))) : word(0)];
    }
});

/* The effect of a scalar interval on the actual arrays at the point of
 * the call. Each translucent pixel gets its own independent over result. */
function eachPixel(m, w, blend, column) {
    return (out, input, start, end, use, marks, x0) => {
        if (out !== OUT || input !== IN || use !== blend || marks !== MORE || x0 !== column ||
            !Number.isInteger(start) || !Number.isInteger(end) || start < 0 || end < start || end > w)
            throw new Error("draw_each needs the row and a subinterval");
        let faint = word(0);
        for (let x = start; x < end; x++) {
            const p = m.read(IN + 4 * x, 1, 32)[0], old = m.read(OUT + 4 * x, 1, 32)[0];
            m.operands.push([p, m.front[x]], [old, m.previous[x]]);
            const now = blend ? blendedPixel(p, old, m.mixed[x]) : sourcePixel(p);
            const place = MORE + 2 * ((x0 + x) >> 4), bit = BitVecVal(1 << ((x0 + x) % 16), 16);
            const marked = m.read(place, 1, 16)[0].or(If(now.ne(old), bit, 0));
            m.put(place, split(marked, 2));
            m.put(OUT + 4 * x, split(now, 4));
            faint = faint.or(If(faintPixel(now), word(1), word(0)));
        }
        return faint;
    };
}

proof("FRAME_COLOR", [...pairs([0, 1, 15, 17, 31, 32], [0, 1]).map(([w, blend]) => [w, blend, 13]),
    ...pairs([0, 1], alignments).map(([blend, column]) => [16, blend, column])],
function* frame_row(execute, w, blend, column) {
    const prepare = m => {
        rowBefore(m, w, true);
        m.operands = [];
        m.replaced.draw_each = eachPixel(m, w, blend, column);
        return [OUT, IN, w, blend, MORE, column];
    };
    for (const m of execute(prepare)) {
        yield* m.operands;
        const row = m.front.map((p, x) => blend ? blendedPixel(p, m.previous[x], m.mixed[x]) : sourcePixel(p));
        yield* rowAfter(m, column, row);
        // A block made entirely of endpoints can carry a translucent
        // background through without reporting it. As in test/drawn.c,
        // every *changed* translucent result must contribute. The scalar
        // path may also report an unchanged one.
        const counted = row.map((p, x) => {
            const first = x & ~15;
            if (!blend || first + 16 > w) return faintPixel(p);
            return And(faintPixel(p), Or(m.front.slice(first, first + 16).map(faintPixel)));
        });
        yield [m.returned, If(Or(counted), word(1), word(0))];
        yield Implies(Or(row.map((p, x) => And(p.ne(m.previous[x]), faintPixel(p)))), m.returned.eq(1));
        yield Implies(m.returned.ne(0), Or(row.map(faintPixel)));
    }
});

proof("FRAME_COLOR", [...[0, 1, 2, 3, 4, 17, 18, 20, 32].map(w => [w, 13]), ...alignments.map(column => [16, column])],
function* frame_clear(execute, w, column) {
    const prepare = m => {
        rowBefore(m, w, false);
        return [OUT, w, MORE, column];
    };
    for (const m of execute(prepare)) yield* rowAfter(m, column, many(w, () => word(0)));
});

proof("WEBP", [[1, 1], [5, 3], [8, 1], [10, 1], [16, 2], [25, 1], [35, 1]], function* webp_opaque(execute, w, h) {
    const stride = 4 * w + 8;
    const prepare = m => {
        m.rows = many(h, y => samples(m, `x${y}_`, IN + y * stride, 4 * w));
        return [IN, stride, w, h];
    };
    for (const m of execute(prepare)) yield [m.returned, oneIf(And(m.rows.flatMap(row => every(row, 3, 4)).map(alpha => alpha.eq(255))))];
});

proof("WEBP", [[1, 1], [5, 3], [8, 1], [10, 1], [16, 2], [35, 2]], function* webp_alpha(execute, w, h) {
    const stride = 4 * w + 8;
    const prepare = m => {
        m.rows = many(h, y => samples(m, `x${y}_`, IN + y * stride, 4 * w));
        return [IN, stride, w, h, OUT];
    };
    for (const m of execute(prepare)) yield* zip(m.read(OUT, w * h), m.rows.flatMap(row => every(row, 3, 4)));
});

// The alpha of 16 pixels: 255 for the opaque ones, but not in hidden squares, and 0 for all others. The result has a bit
// for each opaque one.
proof("WEBP", [[0], [6], [9], [15]], function* webp_visible(execute, hidden) {
    const prepare = m => {
        m.row = samples(m, "x", IN, 16, 32);
        return [OUT, IN, hidden];
    };
    for (const m of execute(prepare)) {
        const opaque = m.row.map(x => Extract(31, 24, x).eq(255));
        yield* zip(m.read(OUT, 16), opaque.map((x, i) => hidden >> (i >> 2) & 1 ? 0 : If(x, byte(255), 0)));
        yield [m.returned, ZeroExt(16, bitsOf(opaque))];
    }
});

// Pixels that are the same as in the last canvas are cleared there, and the new ones are stored. The result is how many of
// the former aren't zero, or -1 if a new one isn't opaque.
proof("WEBP", [[1], [3], [4], [7], [9]], function* webp_same(execute, n) {
    const prepare = m => {
        m.now = samples(m, "x", IN, n, 32);
        m.last = samples(m, "y", ABOVE, n, 32);
        return [IN, ABOVE, n];
    };
    for (const m of execute(prepare)) {
        const same = zip(m.now, m.last).map(([x, y]) => x.eq(y));
        yield* zip(m.read(ABOVE, n, 32), m.now).map(([out, x], i) => [out, If(same[i], word(0), x)]);
        const fine = And(m.now.map((x, i) => Or(same[i], Extract(31, 24, x).eq(255))));
        yield [m.returned, If(fine, Sum(m.now.map((x, i) => If(And(same[i], Not(x.eq(0))), word(1), word(0)))), word(-1))];
    }
});

// These marks are added to n words, or taken away. What is around the words stays.
proof("WEBP", [[1, 0], [1, 1], [2, 0], [2, 1], [3, 0], [3, 1], [4, 0], [4, 1], [5, 0], [5, 1], [6, 0], [6, 1], [7, 0], [7, 1], [8, 0], [8, 1], [11, 0], [16, 1], [17, 1], [19, 0], [24, 0], [25, 1], [33, 0]], function* webp_painted(execute, n, add) {
    const prepare = m => {
        m.words = samples(m, "x", OUT, n + 2, 16);
        m.marks = samples(m, "mark", IN, n, 16);
        return [OUT + 2, IN, n, add];
    };
    for (const m of execute(prepare)) yield* zip(m.read(OUT, n + 2, 16), m.words).map(([out, x], i) => [out, i < 1 || i > n ? x : add ? x.or(m.marks[i - 1]) : x.and(m.marks[i - 1].not())]);
});

// The pixels of a frame without losses are those with a mark, or all of them without marks. The others are zero, and so are
// those without alpha and what is above the first row. The result is zero if a pixel with a mark isn't opaque. Then nobody needs the
// pixels. The part begins in row `top` of the frame, and rows can follow behind it.
proof("WEBP", [[16, 1, 0, 1, 0, 1], [19, 1, 0, 2, 0, 1], [35, 1, 1, 2, 0, 1], [18, 2, 0, 1, 0, 1], [19, 2, 0, 2, 3, 1, 2], [19, 1, 0, 2, 0, 0, 1]], function* webp_changed(execute, w, rows, start, columns, first, marked, top = 0) {
    const words = Math.ceil(w / 16), n = 16 * columns, h = top ? top + rows + 2 : rows;
    const prepare = m => {
        m.pixels = samples(m, "x", IN, w * h, 32);
        m.marks = marked ? samples(m, "mark", ABOVE, words * h, 16) : [];
        m.scratch(OUT, 4 * n * rows);
        return [IN, w, h, 16 * start, top, n, rows, first, marked ? ABOVE : 0, OUT];
    };
    for (const m of execute(prepare)) {
        const all = pairs(range(top, top + rows), range(0, n)).map(([y, i]) => {
            const x = 16 * start + i;
            if (x >= w || y < first) return { has: BoolVal(false), pixel: word(0) };
            const has = marked ? Extract(x % 16, x % 16, m.marks[y * words + (x >> 4)]).eq(1) : BoolVal(true), pixel = m.pixels[y * w + x];
            return { has, pixel: If(And(has, UGT(pixel, 0xffffff)), pixel, word(0)) };
        });
        const fine = marked ? And(all.map(({ has, pixel }) => Implies(has, UGT(pixel, 0xfeffffff)))) : BoolVal(true);
        yield [m.returned, oneIf(fine)];
        yield* zip(m.read(OUT, n * rows, 32), all).map(([out, { pixel }]) => [If(fine, out, 0), If(fine, pixel, 0)]);
    }
});

// The writer predicts from the pixels that a decoder will have: of all levels times their steps, like lossy_block.
proof("LOSSY", [[]], function* lossy_rebuilt(execute) {
    const prepare = m => {
        m.levels = samples(m, "l", IN, 16, 16);
        m.prediction = samples(m, "p", ABOVE, 16);
        m.steps = samples(m, "q", MORE, 16, 16);
        m.margin(MORE + 32, 64);
        return [IN, ABOVE, MORE, OUT];
    };
    for (const m of execute(prepare)) {
        const values = zip(m.levels, m.steps).map(([level, step]) => level.mul(step));
        const rows = differences(four.map(y => four.map(x => values[8 * (y >> 1) + y % 2 + 2 * x]))), out = m.read(OUT, 16);
        yield* inBlock.map(([y, x]) => [out[4 * x + y], pixel(rows[y][x].add(whole(m.prediction[4 * x + y])))]);
    }
});

// Section 12.2: the mean of the pixels above and to the left, which can be missing
proof("LOSSY", pairs([4, 2], pairs([0, 1], [0, 1])).map(x => x.flat()), function* lossy_mean(execute, n, hasAbove, hasLeft) {
    const prepare = m => {
        m.edges = [["a", IN], ["l", ABOVE]].map(([name, start]) => samples(m, name, start, 4 * n));
        return [IN, ABOVE, n, hasAbove, hasLeft];
    };
    for (const m of execute(prepare)) {
        const all = [hasAbove, hasLeft].flatMap((has, i) => has ? m.edges[i] : []).map(whole);
        yield [m.returned, all.length ? UDiv(Sum(all).add(all.length / 2), all.length) : 128];
    }
});

/* ---- GIF: https://www.w3.org/Graphics/GIF/spec-gif89a.txt ---- */

/** marks.h: a bit for each pixel that differs, the first one in the lowest bit */
const marksOf = pairs => bitsOf(pairs.map(([a, b]) => a.ne(b)));

/** The marks for groups of 16 pixels, with these pairs of new and old ones */
const inGroups = pairs => many(Math.ceil(pairs.length / 16), i => marksOf(pairs.slice(16 * i, 16 * i + 16)));

// Section 23: a pixel with the transparent index leaves what is below it. These pixels are zero here, and all others are
// opaque. The row below can be the one that changes.
proof("GIF_ROWS", [[0], [1]], function* gif_blend(execute, same) {
    const prepare = m => {
        m.row = samples(m, "x", IN, 16, 32);
        m.old = samples(m, "old", OUT, 16, 32);
        m.base = same ? m.old : samples(m, "base", ABOVE, 16, 32);
        return [OUT, same ? OUT : ABOVE, IN, LAST];
    };
    for (const m of execute(prepare)) {
        const now = m.row.map((x, i) => If(x.eq(0), m.base[i], x));
        yield* zip(m.read(OUT, 16, 32), now);
        yield [m.read(LAST, 1, 16)[0], marksOf(zip(now, m.old))];
    }
});

function* restored(execute, groups, bits) {
    const n = 16 * groups;
    const prepare = m => {
        m.old = samples(m, "old", OUT, n, bits);
        m.base = samples(m, "base", ABOVE, n, bits);
        return [OUT, ABOVE, LAST, groups];
    };
    for (const m of execute(prepare)) {
        yield* zip(m.read(OUT, n, bits), m.base);
        yield* zip(m.read(LAST, groups, 16), inGroups(zip(m.base, m.old)));
    }
}

// The row becomes the one without the last frame.
proof("GIF_ROWS", [[1], [2]], function* gif_restore(execute, groups) {
    yield* restored(execute, groups, 32);
});

proof("GIF_ROWS", [[1], [3]], function* gif_restore_indices(execute, groups) {
    yield* restored(execute, groups, 8);
});

// The same as gif_blend() for a canvas of indices. Four groups are done at a time, then the rest.
proof("GIF_ROWS", pairs([1, 2, 4, 5, 8], pairs([-1, 0, 7, 255], [0, 1])).map(x => x.flat()), function* gif_indices(execute, groups, transparent, same) {
    const n = 16 * groups;
    const prepare = m => {
        m.row = samples(m, "x", IN, n);
        m.old = samples(m, "old", OUT, n);
        m.base = same ? m.old : samples(m, "base", ABOVE, n);
        return [OUT, same ? OUT : ABOVE, IN, LAST, groups, transparent];
    };
    for (const m of execute(prepare)) {
        const now = m.row.map((x, i) => transparent >= 0 ? If(x.eq(transparent), m.base[i], x) : x);
        yield* zip(m.read(OUT, n), now);
        yield* zip(m.read(LAST, groups, 16), inGroups(zip(now, m.old)));
    }
});

// The same for the first and the last 16 pixels from x to `end`, except where they begin or end with a group. Pixels which are
// the same already don't lose their marks.
proof("GIF_ROWS", pairs([[3, 19], [0, 20], [5, 32], [7, 45], [8, 24]], pairs([-1, 7], [0, 1])).map(x => x.flat()), function* gif_index_ends(execute, x, end, transparent, same) {
    const n = end - x, words = Math.ceil(end / 16), isDrawn = i => i >= 0 && i < n && (x % 16 > 0 && i < 16 || end % 16 > 0 && i >= n - 16);
    const prepare = m => {
        m.row = samples(m, "x", IN, n);
        m.old = samples(m, "old", OUT + x, n);
        m.marks = samples(m, "mark", LAST, words, 16);
        m.base = same ? m.old : samples(m, "base", ABOVE + x, n);
        return [OUT, same ? OUT : ABOVE, IN, x, end, LAST, transparent];
    };
    for (const m of execute(prepare)) {
        const now = zip(m.row, m.base).map(([index, below]) => transparent >= 0 ? If(index.eq(transparent), below, index) : index);
        yield* m.read(OUT + x, n).map((result, i) => [result, isDrawn(i) ? now[i] : m.old[i]]);
        for (const [word, marks] of m.read(LAST, words, 16).entries()) {
            for (let bit = 0; bit < 16; bit++) {
                const i = 16 * word + bit - x, before = Extract(bit, bit, m.marks[word]);
                yield [Extract(bit, bit, marks), isDrawn(i) ? If(now[i].ne(m.old[i]), 1, before) : before];
            }
        }
    }
});

/** The colors of all indices */
function paletteAt(m, address, transparent = -1) {
    m.palette = many(256, i => i === transparent ? word(0) : m.unknown(`palette${i}`, 32));
    m.write(address, m.palette, 32);
}

/** The colors of indices with these upper bits, which this puts into memory */
function colorsIn(m, count, upper) {
    const indices = many(count, i => m.unknown(`i${i}`, 4));
    m.write(IN, indices.map(i => Concat(BitVecVal(upper, 4), i)));
    return indices.map(i => chosen(i, m.palette.slice(16 * upper, 16 * upper + 16)));
}

// A pixel with the transparent index leaves what is below it. frame_palette() makes its color zero, and all others are opaque.
// Here, pixels have 16 different indices. gif_picture is about all of them.
proof("GIF_ROWS", [[1, -1, 0], [1, 7, 0], [1, 7, 1], [2, -1, 1], [2, 255, 0]],
    relies("gif-reader.c", "palette[h->control.transparent] = 0;"),
    function* gif_groups(execute, groups, transparent, same) {
        const n = 16 * groups;
        const prepare = m => {
            m.old = samples(m, "old", OUT, n, 32);
            m.base = same ? m.old : samples(m, "base", ABOVE, n, 32);
            paletteAt(m, MORE, transparent);
            leave(m, "palette");
            m.colors = colorsIn(m, n, transparent === 255 ? 15 : 0);
            return [OUT, same ? OUT : ABOVE, IN, LAST, groups, transparent, MORE];
        };
        for (const m of execute(prepare)) {
            const out = m.read(OUT, n, 32);
            yield* zip(out, zip(m.colors, m.base).map(([color, base]) => If(color.eq(0), base, color)));
            yield* zip(m.read(LAST, groups, 16), inGroups(zip(out, m.old)));
        }
    });

// The same for the first and the last 16 pixels from x to `end`, like gif_index_ends. Pixels which were drawn before are the
// same in both, so they get no marks here.
proof("GIF_ROWS", pairs([[3, 19], [0, 20], [5, 32], [7, 45]], [0, 1]).map(x => x.flat()), function* gif_ends(execute, x, end, same) {
    const n = end - x, words = Math.ceil(end / 16), isDrawn = i => i >= 0 && i < n && (x % 16 > 0 && i < 16 || end % 16 > 0 && i >= n - 16);
    const prepare = m => {
        m.old = samples(m, "old", OUT + 4 * x, n, 32);
        m.marks = samples(m, "mark", LAST, words, 16);
        m.base = same ? m.old : samples(m, "base", ABOVE + 4 * x, n, 32);
        paletteAt(m, MORE);
        leave(m, "palette");
        m.colors = colorsIn(m, n, 0);
        return [OUT, same ? OUT : ABOVE, IN, x, end, LAST, MORE];
    };
    for (const m of execute(prepare)) {
        const now = zip(m.colors, m.base).map(([color, below]) => If(color.eq(0), below, color)), out = m.read(OUT + 4 * x, n, 32);
        yield* out.map((result, i) => [result, isDrawn(i) ? now[i] : m.old[i]]);
        for (const [word, marks] of m.read(LAST, words, 16).entries()) {
            for (let bit = 0; bit < 16; bit++) {
                const i = 16 * word + bit - x, before = Extract(bit, bit, m.marks[word]);
                yield [Extract(bit, bit, marks), isDrawn(i) ? If(out[i].ne(m.old[i]), 1, before) : before];
            }
        }
    }
});

// Section 20: a frame can be smaller than the picture. What is around it, or missing at its end, is transparent. Appendix E: an
// interlaced one has every eighth row first, then those in the middle of them, and so on.
const PASSES = [[0, 8], [4, 8], [2, 4], [1, 2]];
proof("GIF_ROWS", [[20, 0, 20, 60, 1, 0, 3, 0], [40, 3, 35, 105, 1, 0, 3, 0], [9, 2, 5, 15, 2, 1, 3, 0], [20, 9, 9, 27, 2, 1, 3, 0], [30, 1, 20, 37, 1, 0, 3, 0], [18, 1, 17, 17, 1, 0, 3, 0], [33, 2, 31, 93, 1, 0, 3, 0], [20, 0, 20, 60, 1, 2, 3, 0],
    [20, 0, 20, 60, 5, 2, 3, 0], ...[0, 3, 4, 6].map(y => [20, 1, 18, 162, y + 2, 2, 9, 1])], function* gif_picture(execute, width, x, w, written, y, top, h, interlace) {
    const order = interlace ? PASSES.flatMap(([start, step]) => range(start, h, step)) : range(0, h), place = order.indexOf(y - top);
    const start = place * w, count = place < 0 ? 0 : Math.min(Math.max(written - start, 0), w);
    const prepare = m => {
        m.index = samples(m, "i", IN + start, count);
        paletteAt(m, MORE);
        leave(m, "palette");
        return [IN, OUT, width, x, w, written, MORE, y, top, h, interlace];
    };
    for (const m of execute(prepare)) {
        yield* m.read(OUT, width, 32).map((pixel, i) => [pixel, i >= x && i < x + count ? chosen(m.index[i - x], m.palette) : 0]);
    }
});

// The canvas keeps its words if all colors are the same as before. A zero says that no pixel shows this color: its index is the
// transparent one, or behind the end of the palette, which misses_colors() looks for. Here, all colors but 16 are the same.
proof("GIF_ROWS", [[0, -1], ...range(0, 256, 16).map((first, i) => [first, i % 4 === 3 ? -1 : first + i])], relies("gif-reader.c", "return same_colors(g) && !misses_colors(g);"), function* gif_same(execute, first, transparent) {
    const prepare = m => {
        const colorsOf = name => many(256, i => i >= first && i < first + 16 ? m.unknown(`${name}${i}`, 32) : word(0xff000000 + i));
        [m.palette, m.known] = ["now", "before"].map(colorsOf);
        m.write(MORE, m.palette, 32);
        m.write(IN, m.known, 32);
        leave(m, "palette");
        return [IN, transparent, MORE];
    };
    for (const m of execute(prepare)) {
        const both = zip(m.palette, m.known), isSame = m.returned.eq(1);
        yield ULE(m.returned, 1);
        yield Implies(isSame, And(both.map(([now, before]) => Or(now.eq(before), now.eq(0)))));
        yield Implies(And(both.map(([now, before], i) => i === transparent ? now.eq(0) : now.eq(before))), isSame);
    }
});

/* ---- Animations as video ---- */

// A word of video_color() has the brightness in units of 1/16 and both colors in units of 1/4, all from 16 on. No color is
// brighter than white, 219 * 16, or further away from gray than blue, 224 * 4.
const BRIGHTEST = 219 * 16, BLUEST = 224 * 4;
const brightnessOf = x => [Extract(15, 0, x), Extract(31, 16, x)].map(half => ZeroExt(16, LShR(half, 10))).reduce((low, high) => low.add(high.mul(64)));
const [redOf, blueOf] = [0, 16].map(at => x => ZeroExt(16, Concat(Extract(at + 15, at + 8, x).and(3), Extract(at + 7, at, x))));

proof("GIF_PLANES", [[]], function* planes_words(execute) {
    const prepare = m => {
        paletteAt(m, m.module.variables.get("planes_palette").start);
        m.index = samples(m, "i", IN, 4);
        return [IN, OUT];
    };
    for (const m of execute(prepare)) yield* zip(m.read(OUT, 4, 32), m.index.map(i => chosen(i, m.palette)));
});

// Reducing a picture calculates weighted sums of rows, then those of columns. reducesToVideo in native/proofs/Spec/Between.lean
// says how far a new value may be from the exact mean: less than 1 level, or 0.63 where all pixels have one color. These parts
// of a level add up at most:
//
//   brightness    colors
//   0.501         0.501         planes_columns, which rounds to a level
//   0.004         0.004         planes_rows, which leaves out the lowest bits of its sums
//   0.031         0.016         what planes_rows adds, so that halves always go up
//   0.031         0.125         the numbers in the words
//                 0.125         the weights of rows for colors, see TINT_SUM. They don't matter if all pixels are the same.
//
// Together, this is less than 0.57 for the brightness, and 0.78 for colors. For a single color, it's less than 0.63, because
// its number is a multiple of 1/4 level: without the other parts, it's never more than 1/2 from the nearest level.

// The sums of two new rows and of their colors, for each column of the source. rows: those of the source, in pairs. used[i]
// has a number for both new rows: 1 if they need the first row of pair i, 2 for the second one, 3 for both. In a canvas
// with indices, 16 columns can have one index (1), a change only in the last column of the last row ("last") or
// different indices throughout ("many"). The first two use fixed weights with the same totals, so a difference needs
// to come from the pixels. The others use arbitrary weights up to those totals.
// An empty span must leave the previous sums alone without reading any pixels.
//
// These are the rows of the second line. The first one has them the other way round, and without weights.
const LIGHTS = [254, 190], TINTS = 64000;
const ROWS_BELOW = [[[7], [[3, 3]]], [[3, 4, 5], [[3, 0], [0, 3]]], [[3, 9, 10, 11], [[0, 3], [3, 0]]], [[2, 3, 4, 5, 8, 31], [[3, 0], [0, 3], [0, 3]]], [[2, 3, 4, 5, 8], [[0, 3], [3, 0], [3, 0]]],
    [[0, 1, 2, 3, 4, 5, 6], [[3, 0], [3, 0], [0, 3], [0, 3]]], [range(20, 30), [[3, 0], [3, 3], [3, 3], [3, 3], [0, 3]]],
    [[2, 3, 6, 7], [[3, 0], [0, 3]]], [[2, 3, 4, 5], [[3, 2], [1, 3]]], [[2, 3, 4, 5, 8], [[3, 0], [1, 3], [0, 1]]]];
proof("GIF_PLANES", ROWS_BELOW.flatMap(([rows, used]) => [[rows, used, 0], [rows, used, 1], [rows, used, 1, 1], [rows, used, 1, "last"], [rows, used, 1, "many"],
    [rows, used, 0, "empty"], [rows, used, 1, "empty"]]),
relies("gif-planes.c", ".any = { a.weight[0] | b.weight[0], a.weight[1] | b.weight[1] },"),
relies("gif-planes.c", "ROWS_MOST = 254"), relies("gif-planes.c", "TINT_SUM = 64000"),
function* planes_rows(execute, rows, used, indexed, block = 0) {
    const empty = block === "empty", fixedWeights = empty || block === 1 || block === "last";
    const w = block ? 24 : 12, start = 4, end = block ? 20 : 10, columns = block ? 16 : 8, distance = w + 8, count = used.length;
    // For a single source row weigh_line uses half the total. Each weight must fit in a signed 16-bit lane.
    const tints = fixedWeights && rows.length === 1 ? TINTS / 2 : TINTS;
    const needs = (k, i) => used[i >> 1][k] >> i % 2 & 1;
    /** Numbers with this sum, for the rows that count */
    const shared = (sum, counts) => { const all = rows.filter((_, i) => counts(i)).length; let left = sum; return rows.map((_, i) => { const part = !counts(i) ? 0 : Math.ceil(left / (all - rows.slice(0, i).filter((_, j) => counts(j)).length)); left -= part; return part; }); };
    const prepare = m => {
        const size = indexed ? 1 : 4;
        m.lights = fixedWeights ? [0, 1].map(k => shared(LIGHTS[k], i => needs(k, i)).map(byte)) : [0, 1].map(k => rows.map((_, i) => needs(k, i) ? m.unknown(`light${k}_${i}`, 8) : byte(0)));
        m.tints = fixedWeights ? shared(tints, () => true).map(x => BitVecVal(x, 16)) : rows.map((_, i) => m.unknown(`tint${i}`, 15));
        for (let i = 0; i < count; i++) {
            const both = [2 * i, 2 * i + 1], at = ABOVE + 96 * (count + i), weigh = (list, x) => x < rows.length ? whole(list[x]) : word(0);
            m.write(at, [0, 1].flatMap(k => both.flatMap(x => Array(4).fill(weigh(m.lights[k], x)).flatMap(x => [low16(x), low16(x.shl(6))]))), 16);
            m.write(at + 64, Array(4).fill(both.map(x => low16(weigh(m.tints, x)))).flat(), 16);
            m.write(at + 80, [...both.map(x => rows[x] ?? rows[0]), ...used[i].map(x => +(x > 0))].map(word), 32);
            m.write(at - 96 * count, Array(80).fill(byte(0)));
            m.write(at - 96 * count + 80, [...both.map(x => rows.toReversed()[x] ?? rows[0]), 1, 1].map(word), 32);
        }
        m.write(MORE, [[count, 0, 1, 1, 1], [count, rows.length % 2, ...LIGHTS, tints]].flat().map(word), 32);
        leave(m, "planes_pairs");
        if (empty) {
            m.old = samples(m, "sum", OUT, 4 * distance, 16);
            return [IN, ABOVE, MORE, OUT, w, indexed, start, start];
        }
        const index = (x, i) => !fixedWeights ? x * rows.length + i : Number(block === "last" && x === columns - 1 && i === rows.length - 1);
        const palette = fixedWeights && many(block === 1 ? 1 : 2, i => m.unknown(i ? "last" : "word", 32));
        m.words = many(columns, x => rows.map((_, i) => palette ? palette[index(x, i)] : m.unknown(`word${x}_${i}`, 32)));
        if (indexed) m.write(m.module.variables.get("planes_palette").start, palette || m.words.flat(), 32);
        rows.forEach((row, i) => m.write(IN + size * (row * w + start), m.words.map((column, x) => indexed ? byte(index(x, i)) : column[i]), 8 * size));
        m.assumed = fixedWeights ? [] : [...m.lights.map((list, k) => Sum(list.map(whole)).le(LIGHTS[k])), Sum(m.tints.map(whole)).le(tints)];
        return [IN, ABOVE, MORE, OUT, w, indexed, start, end];
    };
    for (const m of execute(prepare)) {
        if (empty) {
            yield* zip(m.read(OUT, m.old.length, 16), m.old);
            continue;
        }
        // The code leaves out rows without a weight, and adds rows before it multiplies them with the same one.
        const fixed = fixedWeights ? [] : m.fixed([...m.lights.flat(), ...m.tints]), here = x => substitute(x, fixed);
        for (let k = 0; k < 4; k++) {
            const weights = k < 2 ? m.lights[k] : m.tints, [most, bits] = k < 2 ? [LIGHTS[k], 5] : [tints, 11], part = [brightnessOf, brightnessOf, blueOf, redOf][k];
            for (const [x, result] of m.read(OUT + 2 * (k * distance + start), columns, 16).entries()) {
                // For one color, the mean is this color. So the numbers are exactly those that all others only come close to.
                if (block === 1) {
                    yield [result, low16(LShR(part(m.words[x][0]).mul(most).add((1 << bits - 1) + Math.floor((k < 2 ? 16 * most / 32 : 4 * most / 64))), bits))];
                    continue;
                }
                const sum = new Weighted(zip(weights, m.words[x]).map(([weight, color]) => [whole(here(weight)), part(color)]), most);
                yield new Near(here(result), new Real([[Fraction.of(1, 1 << bits), sum]], Fraction.of(k < 2 ? 16 * most : 4 * most, 1 << bits + (k < 2 ? 5 : 6))), 0.5, { high: 32767 });
            }
        }
    }
});

/** The samples that a term takes for each of its two new pixels, among eight, or for each of four */
const TERM_SAMPLES = { 2: [[[0, 1, 2], [2, 3, 5, 7]], [[4], [4, 6]], [[1, 2, 3, 4], [6]], [[0], [7]]], 4: [[[0, 1], [2, 3], [4], [6, 7]], [[0], [1, 2], [3, 5], [7]], [[1], [0, 3], [4, 5], [6]], [[2, 3], [2], [5, 6], [6, 7]]] };

// The sums of columns, divided by all weights in both directions, are the new pixels. Both rows of two columns share a color. each: so
// many new pixels share their terms. For four of them, there are always two, and the code counts them as two units with a single one.
// 1: there are none, because each new pixel is the mean of two whole samples.
//
// This is the second of two lines, from block `from` on. Its two rows have different weights, unlike the first line.
//
// planes_put is about blocks which stay as they are because they look the same. Here and in planes_copied, no block can stay.
// Otherwise the solver would have to look for numbers whose results are the old values. The exceptions are pictures which
// are completely `known`. A block of them stays if it has the new values already.
proof("GIF_PLANES", [[0, 1, 1, 16384, [254, 190], 64000, 2], [1, 3, 1, 15000, [253, 31], 63990, 2], [0, 2, 2, 16384, [200, 254], 64000, 2], [0, 1, 3, 16383, [127, 254], 63999, 2], [0, 1, 4, 16384, [254, 128], 64000, 2], [0, 1, 5, 16384, [254, 100], 64000, 2],
    [0, 1, 2, 16384, [254, 77], 64000, 4], [1, 3, 2, 15000, [253, 254], 63990, 4], [0, 1, 0, 16384, [254, 128], 64000, 1], [1, 3, 0, 16384, [253, 200], 63990, 1],
    [0, 1, 1, 16384, [254, 190], 64000, 2, 1], [0, 1, 2, 16384, [190, 254], 64000, 2, 1], [0, 1, 2, 16384, [254, 190], 64000, 4, 1], [0, 1, 0, 16384, [190, 254], 64000, 1, 1]],
function* planes_columns(execute, from, blocks, terms, across, lights, tint, each, known = 0) {
    const largest = [...lights, tint, tint].map((all, k) => (k < 2 ? BRIGHTEST * all + 16 + all / 2 : BLUEST * all + 1024 + all / 16) / (k < 2 ? 32 : 2048) | 0); // see planes_rows
    const halved = each === 1, w = halved ? 16 * blocks : 60, distance = w + 8, words = Math.ceil(8 * blocks / 16), start = 8 * words, quarter = 2 * start, n = 8 * blocks, units = halved ? 0 : n / each;
    const samplesOf = (unit, term) => TERM_SAMPLES[each][(unit + term) % 4];
    const placeOf = (unit, term) => (unit * 11 + term * 13) % (w - 7);
    const sampleOf = (x, term, k) => halved ? 2 * x + k : placeOf(Math.floor(x / each), term) + samplesOf(Math.floor(x / each), term)[x % each][k];
    const prepare = m => {
        m.sums = many(4, k => many(distance, x => known ? BitVecVal(largest[k], 15) : m.unknown(`s${k}_${x}`, 15)));
        m.sums.forEach((row, k) => m.write(IN + 2 * distance * k, row.map(x => ZeroExt(1, x)), 16));
        m.weights = many(n, i => {
            if (halved) return [Array(2).fill(BitVecVal(across / 2, 15))];
            const picks = many(terms, t => samplesOf(Math.floor(i / each), t)[i % each]), rest = across + 1 - picks.flat().length;
            // Known ones are 1, except the first.
            return picks.map((list, t) => list.map((_, k) => known ? BitVecVal(t + k ? 1 : rest, 15) : m.unknown(`w${i}_${t}_${k}`, 15)));
        });
        for (let unit = 0; unit < units; unit++) {
            for (let t = 0; t < terms; t++) {
                const at = ABOVE + 48 * (unit * terms + t), lists = samplesOf(unit, t), lanes = 8 / each;
                m.write(at, lists.flatMap(list => many(lanes, k => k < list.length ? [2 * list[k], 2 * list[k] + 1] : [128, 128]).flat()).map(byte));
                m.write(at + 16, lists.flatMap((list, i) => many(lanes, k => k < list.length ? ZeroExt(1, m.weights[each * unit + i][t][k]) : BitVecVal(0, 16))), 16);
                m.write(at + 32, [placeOf(unit, t), 0, 0, 0].map(word), 32);
            }
        }
        m.write(MORE, [[1, 0, 100, 50, 1000], [1, 0, ...lights, tint]].flat().map(word), 32);
        m.old = samples(m, "old", OUT, 6 * quarter);
        m.scratch(LAST + 4 * words, 4 * words); // planes_put is about the marks.
        const given = [IN, ABOVE, MORE, OUT, LAST, w, from, blocks, each === 2 ? terms : 1, across, known, { 2: 0, 4: 1, 1: 2 }[each]];
        if (known) return given;
        const atMost = (list, most) => new Weighted(list.map(x => [whole(x), word(1)]), most).claims(), lists = m.weights.map(list => list.flat());
        // The second ones follow from the first ones, but the solver takes minutes to find that out.
        m.assumed = halved ? [] : [...lists.flatMap(list => atMost(list, across)), ...many(n / 2, x => atMost([...lists[2 * x], ...lists[2 * x + 1]], 2 * across)).flat()];
        m.assumptions = m.sums.flatMap((row, k) => row.map(x => new Limit(x, largest[k])));
        m.choose = () => {
            const chosen = {}, all = random.one([0, 1]); // Sometimes all sums are the largest ones.
            m.sums.forEach((row, k) => row.forEach(x => chosen[x.name] = all ? largest[k] : random.between(0, largest[k])));
            for (const list of halved ? [] : lists) {
                let left = across;
                for (const [i, x] of list.entries()) left -= chosen[x.name] = i === list.length - 1 ? left : random.between(0, left);
            }
            return chosen;
        };
        return given;
    };
    for (const m of execute(prepare)) {
        const parts = (row, x) => m.weights[x].flatMap((list, t) => list.map((weight, k) => [whole(weight), whole(m.sums[row][sampleOf(x, t, k)])]));
        const out = m.read(OUT, 6 * quarter), at = [y => x => 4 * start + 16 * words * y + x, k => x => (4 + k) * quarter + start + x];
        if (known) {
            // White, and next to it the colors that are the furthest away from gray
            yield* many(2 * n, i => [out[at[0](Math.floor(i / n))(i % n)], 219 + 16]);
            yield* many(n, i => [out[at[1](Math.floor(2 * i / n))(i % (n / 2))], 224 + 16]);
            continue;
        }
        for (let x = 8 * from; x < n; x++) {
            for (let y = 0; y < 2; y++) {
                const mean = new Weighted(parts(y, x), across);
                yield new Near(out[at[0](y)(x)], new Real([[Fraction.of(32, 16 * across * lights[y]), mean]], 16), 0.501);
            }
        }
        // U is in front of V in both.
        for (let k = 0; k < 2; k++) {
            for (let x = 4 * from; x < n / 2; x++) {
                const mean = new Weighted([...parts(2 + k, 2 * x), ...parts(2 + k, 2 * x + 1)], 2 * across);
                yield new Near(out[at[1](k)(x)], new Real([[Fraction.of(2048, 4 * 2 * across * tint), mean]], 16), 0.501);
            }
        }
    }
});

// The first row has all changes in either row. The second marks only
// the changes of rounded color for the neighboring squares.
const roundedColor = value => Extract(7, 3, value.add(4));
// How far bytes are above other ones, and whether none of these differences is larger than `most`, and their sum no larger than `sum`.
// It is added in the order of the code.
const offsets = (now, old) => zip(now, old).map(([a, b]) => whole(a).sub(whole(b)));
const inFours = (now, old) => many(now.length / 4, i => [now, old].map(list => list.slice(4 * i, 4 * i + 4).map(whole)).map(([a, b, c, d]) => a.add(b).add(c.add(d))).reduce((a, b) => a.sub(b)));
const allWithin = (list, most) => And(list.map(x => within(x, -most, most)));
// A block stays as it is if nobody sees a difference, see slackOf() in Results.lean. In the last one, only some colors are in the picture.
proof("GIF_PLANES", [[3, 0, 4, 0], [3, 2, 4, 0], [1, 0, 4, 23], [1, 0, 4, 5], [1, 0, 4, 284], [1, 0, 1, 23], [2, 1, 3, 88]], function* planes_put(execute, blocks, block, colors, step) {
    const words = Math.ceil(blocks / 2), quarter = 8 * words, places = many(24, i => i < 16 ? (i >> 3) * 16 * words + 8 * block + i % 8 : (4 + (i - 16 >> 2)) * quarter + 4 * block + i % 4);
    const prepare = m => {
        m.values = samples(m, "x", IN, 24);
        m.old = samples(m, "old", OUT, 6 * quarter);
        return [IN, OUT, blocks, block, colors, step];
    };
    for (const m of execute(prepare)) {
        const old = places.map(i => m.old[i]), away = offsets(m.values, old), light = away.slice(0, 16), [f0, f1, f2, f3] = inFours(m.values.slice(0, 16), old.slice(0, 16));
        const tints = [16, 20].map(at => many(4, i => i < colors ? away[at + i] : word(0)));
        const limits = [...light.map(x => within(x, -(step >> 2), step >> 2)), ...tints.flat().map(x => within(x, -(step >> 3), step >> 3)),
            ...many(4, i => within(light[2 * i].add(light[2 * i + 1]).add(light[2 * i + 8].add(light[2 * i + 9])), -(step >> 1), step >> 1)),
            allWithin([f0.add(f2).add(f1.add(f3))], Math.floor(step / 3)), allWithin([16, 20].flatMap(at => inFours(...[m.values, old].map(list => many(4, i => i < colors ? list[at + i] : byte(0))))), Math.floor(colors * step / 32))];
        // A question for each limit, as in shrink_marks: if the block isn't new, it holds, and if it isn't old, one of them doesn't.
        const after = m.read(OUT, 6 * quarter), inOne = list => Concat(list), its = inOne(places.map(i => after[i])), same = its.eq(inOne(old)), isTaken = its.eq(inOne(m.values));
        for (const limit of limits) yield Or(isTaken, limit);
        yield Or(same, Not(And(limits)));
        const now = [...m.old];
        zip(places, m.values, old).forEach(([place, x, before]) => now[place] = If(same, before, x));
        yield* zip(after, now);
        const changed = zip(m.values, old).map(([x, before]) => x.ne(before));
        const marks = many(8, i => Or(changed[i], changed[i + 8], changed[16 + (i >> 1)], changed[20 + (i >> 1)]));
        const different = zip(m.values, old).map(([x, before]) => roundedColor(x).ne(roundedColor(before)));
        const color = many(8, i => Or(different[16 + (i >> 1)], different[20 + (i >> 1)]));
        yield [whole(low16(m.returned)), If(same, word(0), whole(bitsOf([...marks, ...color])))];
    }
});

// The second row of a line begins with the marks of changed colors, one for each column of both rows. A decoder mixes each color
// with those around it. So these marks count for one more pixel on every side, also in the rows above and below the line.
proof("GIF_PLANES", [[1, 1, 0, 1], [16, 2, 0, 2], [37, 3, 1, 2], [128, 2, 0, 1], [129, 3, 1, 3], [250, 2, 1, 2], [360, 4, 1, 3]], function* planes_spread(execute, w, lines, first, end) {
    const words = Math.ceil(w / 16), rows = 2 * lines;
    const prepare = m => {
        m.marks = many(rows, y => samples(m, `m${y}_`, OUT + 2 * words * y, words, 16));
        m.behind = samples(m, "behind", OUT + 2 * words * rows, 7, 16);
        return [OUT, w, lines, first, end];
    };
    for (const m of execute(prepare)) {
        const around = line => many(words, i => bitsOf(many(16, k => Or([-1, 0, 1].map(d => 16 * i + k + d).filter(x => x >= 0 && x < w).map(x => Extract(x % 16, x % 16, m.marks[2 * line + 1][x >> 4]).eq(1))))));
        const now = m.marks.map(row => [...row]), isAsked = line => line >= first && line < end;
        for (let line = 0; line <= lines; line++) {
            const [here, above] = [line, line - 1].map(at => isAsked(at) ? around(at) : null), upper = m.marks[2 * line];
            // The last row of the line before has the colors of both. One that isn't asked for has only these ones.
            if (here && line) now[2 * line - 1] = zip(here, above ? now[2 * line - 1] : here).map(([a, b]) => a.or(b));
            if (here) now[2 * line] = zip(upper, here).map(([a, b], i) => above ? a.or(b).or(above[i]) : a.or(b));
            else if (above && line < lines) now[2 * line] = above;
            if (here) now[2 * line + 1] = zip(upper, here).map(([a, b]) => a.or(b));
        }
        yield* zip(m.read(OUT, words * rows + 7, 16), [...now.flat(), ...m.behind]);
    }
});

// The same without a reduction, for canvases with colors, or with indices of 16 different ones. planes_words is about all others.
// A new pixel is the nearest level, and a color the mean of 2 x 2 pixels. Halves go up. The last
// column and row go on.
proof("GIF_PLANES", [[8, 2, 0, 0], [11, 4, 1, 0], [19, 3, 1, 0], [3, 1, 0, 0], [3, 1, 0, 1], [16, 2, 0, 1], ...pairs([8, 3], [0, 1]).map(([w, indexed]) => [w, 2, 0, indexed, 1])], function* planes_copied(execute, w, h, line, indexed, known = 0) {
    const blocks = Math.ceil(w / 8), words = Math.ceil(8 * blocks / 16), quarter = Math.floor((h + 1) / 2) * 8 * words, rows = [2 * line, Math.min(2 * line + 1, h - 1)], start = 8 * words * line;
    const prepare = m => {
        // Any brightness, and colors below their limit
        const someWord = i => BitVecVal((((37 * i + 9) % 64) << 10 | (71 * i + 5) % BLUEST) + (((23 * i + 2) % 64) << 10 | (131 * i + 8) % BLUEST) * 2 ** 16, 32);
        const upper = 9, size = indexed ? 1 : 4, colors = indexed ? many(16, i => known ? someWord(i) : m.unknown(`palette${i}`, 32)) : [];
        if (indexed) m.write(m.module.variables.get("planes_palette").start + 4 * 16 * upper, colors, 32);
        const read = [...new Set(rows)].map(y => {
            const numbers = many(w, x => !known ? m.unknown(`x${y}_${x}`, indexed ? 4 : 32) : indexed ? BitVecVal((5 * x + 3 * y) % 16, 4) : someWord(w * y + x));
            m.write(IN + size * w * y, indexed ? numbers.map(i => Concat(BitVecVal(upper, 4), i)) : numbers, 8 * size);
            return indexed ? numbers.map(i => chosen(i, colors)) : numbers;
        });
        m.rows = [read[0], read.at(-1)];
        m.old = samples(m, "old", OUT, 6 * quarter);
        m.assumed = [...indexed ? colors : new Set(m.rows.flat())].flatMap(x => [redOf(x), blueOf(x)].map(color => color.le(BLUEST)));
        m.scratch(LAST + 4 * words * line, 4 * words);
        return [IN, OUT, LAST, w, h, line, indexed, known];
    };
    for (const m of execute(prepare)) {
        const out = m.read(OUT, 6 * quarter), now = [...m.old], pixelAt = (y, x) => m.rows[y][Math.min(x, w - 1)];
        const lightAt = (y, x) => 4 * start + 16 * words * y + x, colorAt = (k, x) => (4 + k) * quarter + start + (x >> 1);
        const meanOf = sum => pixel(sum.add(16 * 16 + 8).shr(4));
        for (let x = 0; x < 8 * blocks; x++) {
            for (let y = 0; y < 2; y++) now[lightAt(y, x)] = meanOf(brightnessOf(pixelAt(y, x)));
            const four = [0, 1].flatMap(y => [x & ~1, x | 1].map(x => pixelAt(y, x)));
            [blueOf, redOf].forEach((part, k) => now[colorAt(k, x)] = meanOf(Sum(four.map(part))));
        }
        yield* zip(out, now);
        for (let y = 0; y < 2; y++) {
            const marks = m.read(LAST + 4 * words * line + 2 * words * y, blocks);
            for (let x = 0; x < 8 * blocks; x++) {
                const places = [colorAt(0, x), colorAt(1, x), ...y ? [] : [lightAt(0, x), lightAt(1, x)]];
                const value = a => y ? roundedColor(a) : a;
                yield [Extract(x % 8, x % 8, marks[x >> 3]), If(Or(places.map(i => value(now[i]).ne(value(m.old[i])))), BitVecVal(1, 1), 0)];
            }
        }
    }
});

proof("GIF_PLANES", [[0], [1], [64], [65], [150]], function* planes_marks_of(execute, end) {
    const groups = Math.ceil(end / 64);
    const prepare = m => {
        m.bytes = samples(m, "x", IN, 64 * groups);
        return [IN, end, OUT];
    };
    for (const m of execute(prepare)) yield* zip(m.read(OUT, groups, 64), many(groups, i => bitsOf(m.bytes.slice(64 * i, 64 * i + 64).map(x => x.ne(0)))));
});

// marks.c: a mark in any of the rows. Other words stay as they are.
proof("MARKS", [...pairs([1, 2, 3, 5, 6, 8, 9, 11], [[0, 1], [1, 6], [0, 8], [2, 11], [0, 17], [2, 2]]).map(([rows, [start, end]]) => [rows, end + 1, start, end]),
    ...[1, 3, 4, 5, 8, 11, 12, 15].map(rows => [rows, 1, 0, 1])],
function* marks_join(execute, rows, stride, start, end) {
    const prepare = m => {
        m.rows = many(rows, y => samples(m, `x${y}_`, IN + 2 * y * stride, end, 16));
        m.old = samples(m, "old", OUT, end, 16);
        return [IN, stride, rows, start, end, OUT];
    };
    for (const m of execute(prepare)) yield* m.read(OUT, end, 16).map((result, i) => [result, i >= start ? m.rows.map(row => row[i]).reduce((a, b) => a.or(b)) : m.old[i]]);
});

/* ---- Resizer: resize.c ----
 *
 * A new pixel is a weighted mean of the pixels below it. Where these are translucent, the weight of a color is also its
 * alpha. Pixels without any alpha have no color. Results are the nearest numbers, except that floats can be wrong by some
 * millionths, which only matters between two of them. */

const TOP = 1 << 15, OPAQUE_MOST = 257, CLEAR_MOST = 254, LANCZOS_ONE = 1 << 14;

/** Statements about the three colors of a pixel: means whose weights are alphas, all of them as Weighted. The first one is
 * only about its alpha. */
export function* meanColor(out, alpha, colors, alphas, error = CLOSE) {
    yield alpha;
    for (const [result, color] of zip(out, colors)) {
        yield new Near(result, new Real([[1, new Share(255, color, alphas, 255)]]), error, { where: alpha });
        yield Or(out[3].ne(0), result.eq(0));
    }
}

/** The mean of four pixels: statements about its alpha and its colors */
const OF_FOUR = 4 * 255;
export const alphaOfFour = (pixels, most = OF_FOUR) => new Weighted(pixels.map(p => [whole(p[3]), word(255)]), most);
export const colorsOfFour = pixels => many(3, c => new Weighted(pixels.map(p => [whole(p[3]), whole(p[c])]), OF_FOUR));

// Each new pixel is the mean of two by two. Four of them make a group: opaque, invisible, or neither of both. The first row
// can be a held one.
proof("RESIZE", [[0, 0, "opaque", "opaque", "opaque"], [0, 1, "opaque"], [1, 0, "opaque", "opaque"], [1, 1, "hidden"], [1, 0, "any"], [1, 1, "any", "opaque"],
    [1, 0, "hidden", "any"]],
function* resize_half(execute, clear, held, ...groups) {
    const n = 4 * groups.length;
    const prepare = m => {
        const rows = [["a", IN], ["b", ABOVE]].map(([name, start]) => {
            const row = fours(samples(m, name, start, 8 * n)).flatMap((pixel, x) => {
                const group = groups[x >> 3];
                return group === "any" ? pixel : pixel.with(3, byte(group === "opaque" ? 255 : 0));
            });
            m.write(start, row);
            return row;
        });
        m.pixels = many(n, i => rows.flatMap(row => [0, 1].map(k => row.slice(8 * i + 4 * k, 8 * i + 4 * k + 4))));
        for (const [i, group] of groups.entries()) {
            if (group !== "any") continue;
            const alphas = m.pixels.slice(4 * i, 4 * i + 4).flatMap(pixel => pixel.map(p => p[3]));
            m.assumed.push(Or(alphas.map(a => a.ne(255))), Or(alphas.map(a => a.ne(0))));
        }
        return [...held ? [ABOVE, IN, 0] : [IN, 0, ABOVE - IN], OUT, n, clear];
    };
    for (const m of execute(prepare)) {
        for (const [i, pixels] of m.pixels.entries()) {
            const out = m.read(OUT + 4 * i, 4), alphas = alphaOfFour(pixels), alpha = new Near(out[3], new Real([[Fraction.of(1, OF_FOUR), alphas]]), CLOSE), group = groups[i >> 2];
            if (group === "any") {
                yield* meanColor(out, alpha, colorsOfFour(pixels), alphas);
                continue;
            }
            yield alpha;
            for (let c = 0; c < 3; c++) yield group === "opaque" ? new Near(out[c], new Real(pixels.map(p => [0.25, whole(p[c])])), CLOSE) : [out[c], 0];
        }
    }
});

// Rows times weights, in sums of 16 bits from -32768 on. These don't overflow as long as all weights of rows together are at
// most 257.
proof("RESIZE", pairs([-1, 1, 2, 4], [0, 1]), function* resize_add(execute, kind, start) {
    const n = Math.abs(kind);
    for (const w of [0, 4, 8]) {
        const stride = 4 * w + 12;
        const prepare = m => {
            m.rows = many(n, k => samples(m, `x${k}_`, IN + stride * k, 4 * w));
            m.weights = samples(m, "w", ABOVE, n, 16);
            m.sums = firstSums(m, 4 * w, start);
            return [IN, stride, ABOVE, kind, OUT, w, start];
        };
        for (const m of execute(prepare)) {
            // The high bit gives the whole mask for binary alpha, by resize_kind.
            const value = (row, i) => kind < 0 ? row[i].and(SignExt(7, Extract(7, 7, row[i | 3]))) : row[i];
            for (const [i, result] of m.read(OUT, 4 * w, 16).entries()) {
                const terms = m.weights.map((weight, k) => weight.mul(ZeroExt(8, value(m.rows[k], i))));
                yield [result, m.sums[i].add(Sum(terms))];
            }
        }
    }
});

/** The sums at OUT, to which the code adds something, or where it starts with new ones */
const firstSums = (m, count, start) => start ? Array(count).fill(BitVecVal(TOP, 16)) : samples(m, "sum", OUT, count, 16);

/** Part of the sum for a channel, which gets multiplied by alpha */
const weightedChannel = (row, i, weight) => new Real([[Fraction.of(weight, 255), whole(row[i | 3]).mul(i % 4 === 3 ? 255 : whole(row[i]))]]);

// Up to eight rows times weights with seven bits, and whether all of their pixels are opaque. Some of the rows can be missing.
proof("RESIZE", [2, 4, 6, 8].flatMap(n => [[n, n, 0], [n, n, 1], [n, n - 1, 0]]), function* resize_dots(execute, n, count, start) {
    // The code has products with a sign, of samples that are 128 less.
    const less = (x, weight) => SignExt(8, x.xor(0x80)).mul(weight), sample = BitVec("sample", 8), factor = ZeroExt(9, BitVec("factor", 7));
    yield [less(sample, factor).add(factor.mul(128)), factor.mul(ZeroExt(8, sample))];
    for (const w of [0, 4, 8]) {
        const stride = 4 * w + 4, prepare = m => {
            m.rows = many(count, k => samples(m, `x${k}_`, IN + stride * k, 4 * w));
            m.weights = many(8, k => k < count ? ZeroExt(9, m.unknown(`w${k}`, 7)) : BitVecVal(0, 16));
            m.write(ABOVE, m.weights, 16);
            m.sums = firstSums(m, 4 * w, start);
            return [IN, stride, count, ABOVE, n, OUT, w, start];
        };
        for (const m of execute(prepare)) {
            for (const [i, result] of m.read(OUT, 4 * w, 16).entries()) yield [result, m.sums[i].add(Sum(m.rows.map((row, k) => less(row[i], m.weights[k])))).add(Sum(m.weights.slice(0, count)).mul(128))];
            yield [m.returned, oneIf(And(m.rows.flatMap(row => every(row, 3, 4).map(a => a.eq(255)))))];
        }
    }
});

/** What a product of a color and an alpha adds with this weight, about 1 / 255 of it. The code multiplies numbers with signs. */
const factorOf = weight => Math.floor((Math.floor(weight * 65536 / 255) + 1) / 2), lessTop = product => SignExt(16, product.xor(TOP));
const addedFor = (scaled, factor) => low16(scaled.add(1 << 14).shr(15)).add(factor);
const addedBy = (product, weight) => addedFor(lessTop(product).mul(factorOf(weight)), factorOf(weight));

// A row with colors times alpha, and alpha itself times 255, all divided by 255. One weight at a time. The errors are why the
// weights have a sum of 254 at most: with 254 rows, sums are up to 254 * 256.5 < 65536. A color never adds more than alpha,
// and alpha at most 1 more than 255 times the weight.
proof("RESIZE", pairs(range(1, 255, 32), [0, 1]), function* resize_add_clear(execute, least, start) {
    const weights = range(least, Math.min(least + 32, 255));
    // A product that is larger by one never adds less: before the multiplication, it is larger by one, then by the factor, and
    // rounding keeps the order. So no product of an alpha with a color adds more than the one with 255.
    const product = BitVec("product", 16), any = BitVec("any", 32);
    yield Or(product.eq(65535), lessTop(product.add(1)).eq(lessTop(product).add(1)));
    for (const weight of weights) {
        const factor = factorOf(weight);
        yield any.add(1).mul(factor).eq(any.mul(factor).add(factor));
        yield Or(Not(within(any, -TOP * factor, (TOP - 2) * factor)), ULE(addedFor(any, factor), addedFor(any.add(factor), factor)));
        yield ULE(addedBy(BitVecVal(255 * 255, 16), weight), 255 * weight + 1);
    }
    for (const [weight, w] of [...least === 1 ? [[1, 8]] : [], ...weights.map(weight => [weight, 4])]) {
        const prepare = m => {
            m.row = samples(m, "x", IN + 80, 4 * w);
            m.write(ABOVE, [weight], 16);
            m.sums = firstSums(m, 4 * w, start);
            return [IN, 80, ABOVE, OUT, w, start];
        };
        for (const m of execute(prepare)) {
            for (const [i, result] of m.read(OUT, 4 * w, 16).entries()) yield new Near(result.sub(m.sums[i]), weightedChannel(m.row, i, weight), 1.5, { high: 65535 });
            for (const [i, result] of m.read(OUT, 4 * w, 16).entries()) yield [result, m.sums[i].add(addedBy(ZeroExt(8, i % 4 === 3 ? byte(255) : m.row[i]).mul(ZeroExt(8, m.row[i | 3])), weight))];
        }
    }
});

// The same row again and again adds that many times what it adds once, with the same errors.
proof("RESIZE", pairs(range(1, 255, 32), [0, 1]), function* resize_add_clear_again(execute, least, start) {
    for (const [weight, w] of [...least === 1 ? [[1, 0], [1, 8]] : [], ...range(least, Math.min(least + 32, 255)).map(weight => [weight, 4])]) {
        const prepare = m => {
            m.row = samples(m, "x", IN, 4 * w);
            m.write(ABOVE, [weight], 16);
            m.sums = firstSums(m, 4 * w, start);
            m.again = m.unknown("again", 32);
            m.assumed = [within(m.again, 1, Math.floor(254 / weight))];
            return [IN, ABOVE, OUT, OUT + 64, w, start, m.again];
        };
        for (const m of execute(prepare)) {
            for (const [i, [result, before, sum]] of zip(m.read(OUT, 4 * w, 16), m.sums, m.read(OUT + 64, 4 * w, 16)).entries()) {
                const once = sum.sub(TOP);
                yield new Near(once, weightedChannel(m.row, i, weight), 1.5, { high: 65535 });
                yield [result, before.add(low16(m.again).mul(once))];
            }
        }
    }
});

// Check the dispatch to the repeated-row kernel too, including sums from earlier rows.
proof("RESIZE", [[2, 127, 4, 1], [3, 80, 8, 0], [4, 63, 4, 1], [1, 80, 8, 0, 2], [1, 60, 8, 0, 4]],
function* resize_group(execute, again, weight, w, start, n = 1) {
    const prepare = m => {
        m.row = samples(m, "x", IN, 4 * w);
        m.write(ABOVE, many(4, i => i < n ? weight : 0), 16);
        m.sums = firstSums(m, 4 * w, start);
        return [IN, ABOVE, OUT, OUT + 64, w, start, n, again];
    };
    for (const m of execute(prepare)) {
        for (const [i, [result, before, sum]] of zip(m.read(OUT, 4 * w, 16), m.sums, m.read(OUT + 64, 4 * w, 16)).entries()) {
            const once = sum.sub(TOP);
            yield new Near(once, weightedChannel(m.row, i, weight), 1.5, { high: 65535 });
            yield [result, before.add(once.mul(n * again))];
        }
    }
});

// Which rows of opaque and transparent pixels need to mask hidden colors
proof("RESIZE", [[]], function* resize_kind(execute) {
    for (const w of [...range(0, 10), 17, 32]) {
        const prepare = m => {
            m.pixels = samples(m, "x", IN, w, 32);
            return [IN, w];
        };
        for (const m of execute(prepare)) {
            const opaque = m.pixels.map(x => UGE(x, 0xff000000)), plain = m.pixels.map((x, i) => Or(opaque[i], x.eq(0)));
            const binary = m.pixels.map((x, i) => Or(opaque[i], ULT(x, 1 << 24)));
            yield [m.returned, If(And(opaque), word(0), If(And(plain), word(1), If(And(binary), word(-1), word(2))))];
        }
    }
});

// All 32 pixels of the chunk must agree with every row, including the last one.
proof("RESIZE", [[1, 32], [2, 35], [4, 64], [3, 0]], relies("repeats.h", "REPEATS_CHUNK = 32,"),
function* resize_chunk(execute, n, stride) {
    const prepare = m => {
        m.above = samples(m, "above", ABOVE, 32, 32);
        m.rows = many(stride ? n : 1, i => samples(m, `row${i}_`, IN + 4 * stride * i, 32, 32));
        return [ABOVE, IN, 4 * stride, n];
    };
    for (const m of execute(prepare)) {
        const changes = m.rows.flatMap(row => zip(row, m.above).map(([a, b]) => a.ne(b)));
        yield [m.returned, oneIf(Or(changes))];
    }
});

// Whether all pixels of two rows are the same
proof("RESIZE", [[]], function* resize_same(execute) {
    // It looks first where the last rows differed.
    for (const [w, where] of [[1, 0], [3, 7], [16, 0], [18, 1], [18, -5], [32, 9999], [33, 4]]) {
        const prepare = m => {
            m.write(LAST, [where], 32);
            m.scratch(LAST, 4);
            m.last = samples(m, "last", IN, w, 32);
            m.row = samples(m, "x", IN + 4 * w + 8, w, 32);
            return [IN, 4 * w + 8, w, LAST];
        };
        for (const m of execute(prepare)) yield [m.returned, oneIf(And(zip(m.row, m.last).map(([a, b]) => a.eq(b))))];
    }
});

// Which rows differ from the one above, for each 16 pixels. A row can count as different if it isn't, and what was known about
// the rows before moves down. Behind the last 16 pixels, each byte is a way of its own, so there are only few of these.
proof("RESIZE", [[1, 16, ""], [1, 7, ""], [2, 2, ""], [3, 1, ""], [1, 18, ""], [2, 16, "all"], [4, 16, "all"], [16, 16, ""]], function* resize_differ(execute, n, w, last) {
    const stride = 4 * w + 12, chunks = Math.ceil(w / 16);
    const prepare = m => {
        m.rows = [samples(m, "above", ABOVE, w, 32), ...many(n, k => samples(m, `row${k}_`, IN + stride * k, w, 32))];
        // Each has two words, the lower one first. All bits of the higher one mean that the last rows were new.
        m.known = many(2 * chunks, i => last && i % 2 ? word(-1) : m.unknown(`before${i}`, 32));
        m.write(OUT, m.known, 32);
        if (!last) m.assumed = every(m.known, 1, 2).map(x => x.ge(0));
        return [ABOVE, IN, stride, n, w, OUT];
    };
    for (const m of execute(prepare)) {
        const words = m.read(OUT, 2 * chunks, 32);
        for (let i = 0; i < chunks; i++) {
            const [low, high] = words.slice(2 * i, 2 * i + 2), [lower, higher] = m.known.slice(2 * i, 2 * i + 2);
            yield [low, Extract(31 + n, n, Concat(higher, lower))];
            yield [Extract(31 - n, 0, high), Extract(31, n, higher)];
            const differs = many(n, k => Not(And(range(16 * i, Math.min(w, 16 * i + 16)).map(x => m.rows[k][x].eq(m.rows[k + 1][x])))));
            // If all rows before were new and the last one is, too, nobody looks at those between them.
            const all = last && n > 2 ? differs[n - 1] : BoolVal(false);
            for (let k = 0; k < n; k++) yield [Extract(32 - n + k, 32 - n + k, high), If(Or(all, differs[k]), BitVecVal(1, 1), BitVecVal(0, 1))];
        }
    }
});

/** The number of new pixels in a table */
const padded = n => Math.ceil(n / 4) * 4;

/** Where channel i % 4 of pixel i / 4 is in a row that has the same channel of two pixels next to each other */
export const inPairs = i => i - i % 8 + i % 4 * 2 + Math.floor(i / 4) % 2;

/** A table of weights at ABOVE. Each of n new pixels takes them in another order, for other pixels of the source, which have 8
 * bytes. Or all pairs of a new pixel follow the first one, if they are ordered. From the fifth new one on, they are `apart` places further
 * behind. Returns the weights and the numbers of these pixels for each new one. */
function pairsOf(m, each, n, negative, ordered = false, apart = 0) {
    const weights = many(2 * each, i => m.unknown(`w${i}`, negative ? 16 : 15)), all = pairs(range(0, each), [0, 1]);
    const stored = negative ? weights : weights.map(x => ZeroExt(1, x));
    m.weights = weights.map(negative ? signed : whole);
    return many(n, x => {
        const order = all.map(([i, k]) => (2 * i + k + x) % (2 * each)), places = all.map(([i, k]) => (ordered ? x + 2 * i : (3 * x + 2 * i) % (2 * each + 5)) + k + (x < 4 ? 0 : apart));
        for (let i = 0; i < each; i++) {
            const at = ABOVE + 8 * (x * each + i);
            m.write(at, [8 * places[2 * i]], 32);
            m.write(at + 4, order.slice(2 * i, 2 * i + 2).map(k => stored[k]), 16);
        }
        return order.map((k, i) => [m.weights[k], places[i]]);
    });
}

/** Random whole numbers with this sum */
function someWeights(count, total) {
    const cuts = [0, ...many(count - 1, () => random.between(0, total)).sort((a, b) => a - b), total];
    return many(count, i => cuts[i + 1] - cuts[i]);
}
const namedValues = (name, values) => Object.fromEntries(values.map((value, i) => [`${name}${i}`, value]));

// Sums of columns, divided by all weights. These are not negative, and have the same sum for each new pixel. Each sum of rows
// is at most 255 times their weights if all of them were opaque. In rows with transparent pixels, no sum of colors is larger than that of alpha:
// resize_add_clear shows it for translucent pixels, and all others add at most 255 times a weight where alpha adds just that.
// Each translucent row can add 1 too much to alpha, and nothing is clipped. From 255.5 on, alpha would become 256, which has no
// place in its byte. check_alpha() in weights.c shows for all heights that there are not so many rows.
const MOST_ALPHA = Fraction.of(255.375);
proof("RESIZE", pairs([0, 1], [1, 2, 3, 4, 5]),
    relies("resize.c", "COLUMNS_MOST = 1 << 14, OPAQUE_MOST = 257, CLEAR_MOST = 254"),
    relies("test/weights.c", "if (sum < 1 || sum > most || (exact && sum != areas_sum(&axis)))"),
    relies("test/weights.c", "3 * (long) sum < 8 * (long) most_rows"),
    relies("test/weights.c", "if ((p[k].weight[0] || p[k].weight[1]) && p[k].offset != p->offset + 2 * k)"),
    function* resize_finish(execute, clear, each) {
        const w = 12;
        // Each four pixels double the number of ways if they can all be transparent. So the first ones always are, if there are more.
        for (const [start, end, empty] of [[0, 0, 0], [8, 11, 0], clear && each > 1 ? [0, 7, 2 * each + 6] : [0, 7, 0]]) {
            const prepare = m => {
                m.table = pairsOf(m, each, w, false, !clear, empty);
                m.prefix = samples(m, "old", OUT, 4 * start);
                m.scratch(OUT + 4 * end, 4 * upTo(end, 4));
                m.sums = many(4 * (2 * each + w + empty), i => i < 4 * empty ? BitVecVal(0, 16) : m.unknown(`sum${i}`, 16));
                m.write(IN, m.sums.map(x => x.xor(TOP)), 16);
                m.down = ZeroExt(23, m.unknown("down", 9));
                m.across = Sum(m.weights);
                m.assumed = [within(m.down, 1, clear ? CLEAR_MOST : OPAQUE_MOST), within(m.across, 1, 1 << 14)];
                m.assumed.push(...m.sums.map((x, i) => !clear ? whole(x).le(m.down.mul(255)) : i % 4 < 3 ? whole(x).le(whole(m.sums[i | 3])) : whole(x).mul(8).le(m.down.mul(8 * MOST_ALPHA.toNumber()))));
                m.choose = () => {
                    // There are other ways if four new pixels are all transparent. With one weight, that says little about the next ones.
                    const down = random.between(1, clear ? CLEAR_MOST : OPAQUE_MOST), total = random.between(1, 1 << 14), hidden = clear ? random.one([0, 50, 80, 100]) : 0, only = random.often(hidden) && random.between(0, 2 * each - 1);
                    const sums = many(2 * each + w + empty, () => {
                        const some = most => random.one([0, most, random.between(0, most)]), alpha = random.often(hidden) ? 0 : random.often(50) ? 255 * down : some(Number(MOST_ALPHA.mul(down).floor()));
                        return [...many(3, () => some(clear ? alpha : 255 * down)), clear ? alpha : some(255 * down)];
                    });
                    return { down, ...namedValues("w", only === false ? someWeights(2 * each, total) : many(2 * each, i => i === only ? total : 0)), ...namedValues("sum", sums.flat()) };
                };
                return [IN, ABOVE, each, m.down, m.across, OUT, start, end, w, clear];
            };
            for (const m of execute(prepare)) {
                yield* zip(m.read(OUT, m.prefix.length), m.prefix);
                for (const [x, places] of [...m.table.entries()].slice(start, end)) {
                    const out = m.read(OUT + 4 * x, 4);
                    if (x < 4 && empty) {
                        yield* out.map(result => [result, 0]);
                        continue;
                    }
                    const sums = many(4, c => new Weighted(places.map(([weight, at]) => [weight, whole(m.sums[4 * at + c])]), 1 << 14));
                    const all = new Weighted(places.map(([weight]) => [weight, m.down]), 1 << 14);
                    const means = zip(out, sums).map(([x, total]) => new Near(x, new Real([[1, new Share(1, total, all, clear ? MOST_ALPHA : 255)]]), CLOSE));
                    if (clear) yield* meanColor(out, means[3], sums.slice(0, 3), sums[3]);
                    else yield* [...means.slice(0, 3), [out[3], 255]];
                }
            }
        }
    });

// Colors with 16 bits, or colors times alpha minus 32768. An alpha itself counts as 255 then.
proof("RESIZE", [[0], [1]], function* resize_widen(execute, alpha) {
    for (const w of range(0, 10)) {
        const prepare = m => {
            m.pixels = samples(m, "x", IN, 4 * w);
            for (const i of range(4 * w, 4 * padded(w))) m.scratch(OUT + 2 * inPairs(i), 2);
            return [IN, OUT, w, alpha];
        };
        for (const m of execute(prepare)) {
            const out = m.read(OUT, 4 * padded(w), 16);
            for (const [i, color] of m.pixels.entries()) {
                const x = i % 4 === 3 ? BitVecVal(255, 16) : ZeroExt(8, color);
                yield [out[inPairs(i)], alpha ? x.mul(ZeroExt(8, m.pixels[i | 3])).sub(TOP) : x];
            }
        }
    }
});

// Sums of blocks begin with nothing, which is -32768 with alpha.
proof("RESIZE", [[1]], function* resize_start(execute, alpha) {
    for (const n of [0, 8, 24, 64, 72]) {
        const prepare = m => {
            m.scratch(OUT, 2 * n);
            return [OUT, n, alpha];
        };
        for (const m of execute(prepare)) yield* m.read(OUT, n, 16).map(x => [x, alpha ? TOP : 0]);
    }
});

/** How many bits the sums of blocks with these sides have more than a pixel, and the sum of the weights for columns, see
 * resize_block() */
function blockOf(w, h) {
    const bits = 32 - Math.clz32(w * h - 1);
    return { bits, one: Math.floor(((LANCZOS_ONE << bits) + Math.floor(w * h / 2)) / (w * h)) };
}

const BLOCKS = pairs(range(2, 12), [[0, 1], [0, 2], [1, 1]]).map(([n, [alpha, rows]]) => [n, blockOf(n, n).bits, alpha, rows]);

// The sums of n pixels in a row for each block, or of those in two rows. With alpha, colors are multiplied by it, and alpha by
// 255. A sum of these loses its last bits, and is rounded once. Without alpha, sums get up to 15 bits. Then what is in the place of `fresh` ones doesn't
// count. Those with alpha begin with a number.
const FRESH_BLOCKS = [...BLOCKS.filter(([, , alpha]) => !alpha).map(x => [...x, 1]), [2, 2, 0, 1, 5], [2, 2, 0, 2, 5], [2, 2, 1, 1, 1], [3, 4, 1, 1, 1], [5, 5, 1, 1, 1]];
proof("RESIZE", [...[...BLOCKS.map(x => [...x, 1]), [2, 3, 0, 2, 1], [2, 3, 1, 1, 1], ...pairs(BLOCKS.filter(([n]) => n <= 5), [0, 2]).map(x => x.flat()), [2, 2, 0, 1, 5], [2, 2, 0, 2, 5]].map(x => [...x, 0]),
    ...FRESH_BLOCKS.map(x => [...x, 1])], function* resize_blocks(execute, n, bits, alpha, rows, count, fresh) {
        const behind = n === 2 ? 0 : upTo(n, 4), size = 8 * n * count, step = size + 16;
        // The code has products with a sign.
        const product = BitVec("product", 16);
        yield [signed(product.xor(TOP)).add(TOP), whole(product)];
        const prepare = m => {
            m.rows = many(rows, y => samples(m, `x${y}_`, IN + y * step, size));
            for (let y = 0; y < rows; y++) samples(m, `behind${y}_`, IN + y * step + size, 4 * behind);
            m.sums = samples(m, "sum", OUT, 8 * count, 16);
            return [IN, rows === 2 ? step : 0, OUT, n, count, alpha, bits, fresh];
        };
        for (const m of execute(prepare)) {
            const out = m.read(OUT, 8 * count, 16), opaque = [];
            // Two opaque blocks next to each other have a way of their own.
            for (let pair = 0; alpha && pair < count; pair++) {
                const row = m.rows[0].slice(8 * n * pair, 8 * n * (pair + 1));
                opaque.push(isFalse(simplify(substitute(m.condition(), row.map(x => [x, byte(0)])))));
                if (opaque[pair]) yield* every(row, 3, 4).map(a => [a, byte(255)]);
            }
            for (let i = 0; i < 8 * count; i++) {
                const block = Math.floor(i / 4), places = range(block * 4 * n, (block + 1) * 4 * n, 4);
                const colors = m.rows.flatMap(row => places.map(at => ZeroExt(8, row[at + i % 4]))), alphas = m.rows.flatMap(row => places.map(at => ZeroExt(8, row[at + 3])));
                let total;
                if (alpha && opaque[Math.floor(i / 8)]) total = whole(i % 4 === 3 ? BitVecVal(255 * n, 16) : Sum(colors)).mul(255);
                else if (alpha) total = Sum(zip(colors, alphas).map(([x, a]) => signed(a.mul(i % 4 === 3 ? 255 : x).xor(TOP)).add(TOP)));
                else total = Sum(colors).shl(7 - bits);
                if (alpha) total = low16(LShR(total.add(1 << bits - 1), bits));
                yield [out[inPairs(i)], fresh && !alpha ? total : m.sums[inPairs(i)].add(total)];
            }
        }
    });

/** Weights as in the tables of lanczos.c, some of which are negative. Returns the largest sum of their absolute values. The
 * kernel itself leads to 1.59 times their own sum at most, at any place. */
function lanczosWeights(m, count, one = LANCZOS_ONE) {
    const most = Math.floor(one * 16 / 10) + Math.floor(count / 2);
    m.choose = () => {
        const values = someWeights(count, random.between(one, most)).map(x => random.one([1, 1, -1]) * x);
        return Object.fromEntries(Object.entries(namedValues("w", values)).filter(([, x]) => Math.abs(x) < 1 << 15));
    };
    m.assumed = [Sum(m.weights.map(magnitude)).le(most)];
    return most;
}
RELIES.push(["lanczosWeights", ...relies("test/weights.c", "if (all > 1.6 * one + pairs)")]);

/** Where the number for a channel of new pixel x is in a group with four lines: first all channels of a pixel for all lines */
const inGroup = (alpha, x, c, line) => 4 * ((alpha ? 4 : 3) * x + c) + line;
const GROUP = alpha => alpha ? 256 : 192;

/** A table of weights at ABOVE. All pairs of a new pixel follow the first one, which begins with an even sample. */
function pairsInOrder(m, each, n, one) {
    const weights = many(2 * each, i => m.unknown(`w${i}`, 16));
    m.weights = weights.map(signed);
    m.table = many(n + n % 2, x => {
        const order = many(2 * each, k => (k + x) % (2 * each)), start = 2 * x % 6;
        for (let i = 0; i < each; i++) {
            const at = ABOVE + 8 * (x * each + i);
            m.write(at, [i ? 9999 : FIRST + start], 32);
            m.write(at + 4, order.slice(2 * i, 2 * i + 2).map(k => weights[k]), 16);
        }
        return order.map((k, i) => [m.weights[k], start + i]);
    }).slice(0, n);
    m.most = lanczosWeights(m, 2 * each, one);
}
const FIRST = 100; // the first sample that a strip needs
const ORDERED = [relies("test/weights.c", "if (start < previous || start % 2 || start > from + from % 2 - 2 * pairs)"),
    relies("test/weights.c", "if ((p->weight[0] || p->weight[1]) && p->offset != start + 2 * k)")];

/** The numbers of all lines for a strip in the group at OUT. Nobody looks at those behind the last column. */
function* groupOf(m, n, alpha, value) {
    for (let x = 0; x < n; x++) for (const c of range(0, alpha ? 4 : 3)) for (let line = 0; line < 4; line++) yield [m.read(OUT + 2 * inGroup(alpha, x, c, line), 1, 16)[0], value(x, c, line)];
}
const unusedColumn = (m, n, alpha) => { if (n % 2) m.scratch(OUT + 2 * inGroup(alpha, n, 0, 0), 8 * (alpha ? 4 : 3)); };

// The colors of two pixels at a time from four rows, some of which can be the same: both blues of the first row, of the second
// one and so on, then the greens, and then the reds. Behind the last pixel, this is something else.
proof("RESIZE", pairs([0, 1], [[1, 1], [1, 2], [2, 3], [2, 4], [3, 5], [4, 8]]).map(x => x.flat()), function* resize_pack(execute, look, count, w) {
    const rows = [0, 1, 2, 2], prepare = m => {
        m.rows = many(3, k => samples(m, `x${k}_`, IN + 64 * k, 4 * w));
        m.write(ABOVE, rows.map(k => 64 * k), 32);
        m.scratch(OUT, 48 * Math.ceil(count / 2));
        return [IN, ABOVE, count, w, OUT, look];
    };
    for (const m of execute(prepare)) {
        for (let x = 0; x < Math.min(w, 2 * count); x++) for (let c = 0; c < 3; c++) for (let line = 0; line < 4; line++)
            yield [m.read(OUT + 24 * (x >> 1) + 8 * c + 2 * line + x % 2, 1)[0], m.rows[rows[line]][4 * x + c]];
        const seen = Math.min(w, 4 * Math.ceil(count / 2));
        yield [m.returned, look ? oneIf(And(m.rows.flatMap(row => range(0, seen).map(x => row[4 * x + 3].eq(255))))) : 1];
    }
});

// How many new pixels a proof has for so many pairs. The usual numbers have loops of their own.
const widthsOf = each => each === 1 ? [1, 2, 4] : each >= 4 && each < 14 ? [4] : [2];

// Sums of the columns of a strip for four lines at once. The results have 6 more bits than colors. In a picture with alpha they
// are a quarter of the products with that, which is 255 here.
proof("RESIZE", pairs([0, 1], range(1, 15)).flatMap(([alpha, each]) => widthsOf(each).map(n => [alpha, each, n])), ...ORDERED,
    function* resize_packed(execute, alpha, each, n) {
        const samplesOf = 2 * each + 4, prepare = m => {
            m.packed = samples(m, "x", IN, 12 * samplesOf);
            pairsInOrder(m, each, n, LANCZOS_ONE);
            unusedColumn(m, n, alpha);
            return [IN, 12 * samplesOf, ABOVE, FIRST, each, n, OUT, alpha];
        };
        for (const m of execute(prepare)) {
            // No sum is larger than this, so 255 times as much has 32 bits, too.
            if (m.most * 255 * 256 >= 2 ** 31) throw new Error("sums of these weights can be too large");
            for (const [result, [x, c, line]] of groupOf(m, n, alpha, (...place) => place)) {
                const parts = c < 3 && m.table[x].map(([weight, at]) => [weight, whole(m.packed[24 * (at >> 1) + 8 * c + 2 * line + at % 2])]);
                if (!parts) yield [result, 255 * 255 >> 2];
                else if (alpha) yield [result, low16(limited(Sum(parts.map(([weight, sample]) => weight.mul(sample))).mul(255).add(1 << 15).shr(16), -32768, 32767))];
                else yield new Near(result, new Real([[Fraction.of(1, 1 << 8), new Weighted(parts, m.most, 255)]]), 0.5, { low: -32768, high: 32767 });
            }
        }
    });

// The same for lines of blocks with these sides, and for colors times alpha. The four lines begin anywhere, and can be the same.
proof("RESIZE", [...range(1, 15).map(each => [1, each, 1, 1]), ...range(4, 14).map(each => [0, each, 3, 2]), ...pairs([0, 1], [[1, 2, 2], [3, 3, 3], [2, 11, 11], [3, 5, 7], [14, 2, 2]]).map(x => x.flat())], ...ORDERED,
    function* resize_wide(execute, alpha, each, w, h) {
        const { bits, one } = blockOf(w, h), shift = alpha ? 16 : 15, largest = alpha ? Math.floor(65025 * w * h / (1 << bits)) + h : 255 * w * h << 7 - bits;
        for (const n of widthsOf(each)) {
            const width = 2 * each + 4, size = 8 * width, rows = [0, 1, 2, 2], prepare = m => {
                pairsInOrder(m, each, n, one);
                m.lines = many(3, k => many(4 * width, i => alpha ? m.unknown(`x${k}_${i}`, 16) : ZeroExt(1, m.unknown(`x${k}_${i}`, 15))));
                for (const [k, line] of m.lines.entries()) for (const [i, x] of line.entries()) m.write(IN + size * k + 2 * inPairs(i), [alpha ? x.xor(TOP) : x], 16);
                m.write(MORE, rows.map(k => size * k), 32);
                m.assumed.push(...m.lines.flat().map(x => ULE(x, largest)));
                const weigh = m.choose;
                m.choose = () => ({ ...weigh(), ...Object.fromEntries(m.lines.flatMap((line, k) => line.map((_, i) => [`x${k}_${i}`, random.between(0, largest)]))) });
                unusedColumn(m, n, alpha);
                return [IN, MORE, size, ABOVE, FIRST, each, n, OUT, alpha, alpha ? Sum(m.weights) : one];
            };
            for (const m of execute(prepare)) {
                yield* groupOf(m, n, alpha, (x, c, line) =>
                    new Real([[Fraction.of(1, 1 << shift), new Weighted(m.table[x].map(([weight, at]) => [weight, whole(m.lines[rows[line]][4 * at + c])]), m.most, largest)]]))
                    .map(([result, value]) => new Near(result, value, 0.5, { low: -32768, high: 32767 }));
            }
        }
    });

// Sums of lines from resize_packed() and resize_wide() for 16 new pixels. In a picture with alpha, any four of them can be all
// transparent, which makes 16 ways.
proof("RESIZE", [...pairs([0], [1, 2]), ...inParts(4, pairs([1], [1, 2]))], function* resize_sum(execute, alpha, groups) {
    const prepare = m => {
        const weights = many(4 * groups, i => m.unknown(`w${i}`, 16));
        m.weights = weights.map(signed);
        m.write(ABOVE, many(groups, g => [0, 1].flatMap(() => weights.slice(4 * g, 4 * g + 4))).flat(), 16);
        m.values = samples(m, "x", IN, groups * GROUP(alpha), 16);
        lanczosWeights(m, 4 * groups);
        // There are other ways if four new pixels are all transparent.
        const weigh = m.choose;
        if (alpha) m.choose = () => {
            const hidden = many(4, () => random.often(50)), places = range(0, groups).flatMap(g => pairs(range(0, 16).filter(x => hidden[x >> 2]), range(0, 4)).map(([x, line]) => `x${g * GROUP(1) + inGroup(1, x, 3, line)}`));
            return { ...weigh(), ...Object.fromEntries(places.map(name => [name, 0])) };
        };
        return [IN, ABOVE, groups, OUT, alpha];
    };
    for (const m of execute(prepare)) {
        for (let x = 0; x < 16; x++) {
            const sums = many(alpha ? 4 : 3, c => new Weighted(m.weights.map((weight, i) => [weight, signed(m.values[GROUP(alpha) * (i >> 2) + inGroup(alpha, x, c, i % 4)])]), 2 * LANCZOS_ONE));
            yield* newPixel(m.read(OUT + 4 * x, 4), alpha, sums, LANCZOS_ONE);
        }
    }
});

/** A new pixel from the sums of lines, whose weights have the sum `one` */
function* newPixel(out, alpha, sums, one) {
    if (alpha) yield* meanColor(out, new Near(out[3], new Real([[Fraction.of(1, 255 * one / 4), sums[3]]]), 0.501), sums.slice(0, 3), sums[3]);
    else {
        yield* zip(out.slice(0, 3), sums).map(([result, total]) => new Near(result, new Real([[Fraction.of(1, 64 * one), total]]), 0.5));
        yield [out[3], 255];
    }
}

// If a new pixel only depends on one line, that has all of the weights. Then the result is the same as for a sum, which
// resize_sum proves.
proof("RESIZE", pairs([0, 1], [0, 1, 2, 3]), function* resize_copy(execute, alpha, line) {
    const prepare = m => {
        samples(m, "x", IN, GROUP(alpha), 16);
        m.write(ABOVE, many(8, i => i % 4 === line ? LANCZOS_ONE : 0), 16);
        m.scratch(MORE, 64);
        return [IN, line, OUT, ABOVE, MORE, alpha];
    };
    for (const m of execute(prepare)) {
        const copy = m.read(OUT, 64), sum = m.read(MORE, 64);
        // Without any alpha, the colors come from a division by zero until they are cleared.
        for (const [i, result] of copy.entries()) yield [result, alpha && i % 4 < 3 ? If(sum[i | 3].eq(0), byte(0), sum[i]) : sum[i]];
    }
});

/** The smallest rectangle around all pixels which have changed. It is zero if there are none. Each change has a column, a row
 * and a condition. */
function* surrounding(rect, changes) {
    const end = (axis, last) => changes.toSorted((a, b) => last ? a[axis] - b[axis] : b[axis] - a[axis]).reduce((result, place) => If(place[2], word(place[axis]), result), word(0));
    for (const axis of [0, 1]) {
        yield [rect[axis], end(axis, false)];
        yield [rect[axis + 2], If(Or(changes.map(x => x[2])), end(axis, true).sub(end(axis, false)).add(1), 0)];
    }
}

/** Where the pixel in column x and row y belongs, for each value of the tag Orientation in EXIF, and the width of the picture */
function oriented(orientation, x, y, w, h) {
    const left = w - 1 - x, up = h - 1 - y;
    return { place: [[x, y], [left, y], [left, up], [x, up], [y, x], [up, x], [up, left], [y, left]][orientation - 1], width: orientation >= 5 ? h : w };
}

// The chosen columns of a row go to their places, and all others stay. The smallest rectangle around all pixels which have changed so far is noted.
proof("RESIZE", [...range(1, 9).flatMap(orientation => (orientation === 1 ? [1, 2, 5, 8] : [1, 3]).map(w => [orientation, w, []])), [2, 8, []], [2, 12, []], [1, 3, [1, 0, 1, 1]], [6, 3, [0, 2, 3, 1]],
    [1, 8, [], 1, 7], ...range(2, 9).map(orientation => [orientation, 4, [], 1, 3])],
    function* resize_place(execute, orientation, w, changed, start = 0, end = w) {
        const h = 3, y = 1;
        const prepare = m => {
            m.row = samples(m, "x", IN, w, 32);
            m.old = samples(m, "old", OUT, w * h, 32);
            m.write(LAST, changed.length ? changed : [0, 0, 0, 0], 32);
            return [IN, OUT, w, h, y, orientation, LAST, start, end];
        };
        for (const m of execute(prepare)) {
            const places = new Map(), { width } = oriented(orientation, 0, 0, w, h);
            for (const [x, value] of m.row.entries()) {
                if (x < start || x >= end) continue;
                const [column, row] = oriented(orientation, x, y, w, h).place;
                places.set(row * width + column, value);
            }
            yield* m.read(OUT, w * h, 32).map((result, i) => [result, places.get(i) ?? m.old[i]]);
            // Two opposite corners stand for what has changed before.
            const corners = changed.length ? [[changed[0], changed[1]], [changed[0] + changed[2] - 1, changed[1] + changed[3] - 1]] : [];
            const changes = [...places].map(([i, value]) => [i % width, Math.floor(i / width), m.old[i].ne(value)]);
            yield* surrounding(m.read(LAST, 4, 32), [...changes, ...corners.map(corner => [...corner, BoolVal(true)])]);
        }
    });

/** The samples below the new one i, and which share of it is above each of them */
const sharesOf = (i, source, now) => range(0, source).map(j => [j, Math.min((i + 1) * source, (j + 1) * now) - Math.max(i * source, j * now)])
    .filter(([, share]) => share > 0).map(([j, share]) => [j, Fraction.of(share, source)]);

/** What a channel of a new pixel should be: the mean of the area below it */
const meanOfArea = (pixels, w, c, across, down) => new Real(pairs(across, down).map(([[j, a], [k, b]]) => [a.mul(b), whole(pixels[4 * (k * w + j) + c])]));

/** Unknown pixels at IN which are all opaque */
function opaquePixels(m, count, margin = 0) {
    const pixels = samples(m, "x", IN, 4 * count, 8, { margin });
    m.write(IN, pixels.map((x, i) => i % 4 === 3 ? byte(255) : x));
    return pixels;
}

// A bad size or orientation is refused before the first allocation or read of pixels.
proof("RESIZE", [
    [1, 1, 0, 1, 1], [1, 1, 1, 0, 1], [8193, 1, 1, 1, 1], [1, 8193, 1, 1, 1],
    [1, 1, 2, 1, 1], [1, 1, 1, 2, 1], [1, 1, 1, 1, 0], [1, 1, 1, 1, 9],
], function* resize_areas(execute, w, h, newW, newH, orientation) {
    for (const m of execute(() => [IN, OUT, w, h, newW, newH, orientation, 0, 0, 0, 0])) {
        yield [m.returned, 0];
        yield [m.read(LAST, 1, 32)[0], LAST + 16];
    }
});

// Only the indicated request fails, even when the function tries other allocations afterwards.
function areaMemory(m, fail = 0) {
    m.scratch(LAST, 0x8000);
    m.write(LAST + 4, [fail], 32);
}

// The filter, line, table and sums, then the comparison and its three buffers. The half-size
// filter needs only the filter, line and a spare row. A failure must not consume or produce pixels.
proof("RESIZE", [
    ...many(8, i => [64, 6, 4, 3, 1, i + 1, "memory"]),
    [64, 1, 4, 1, 0, 5, "memory"], // A single opaque row also needs the comparison.
    ...many(3, i => [4, 4, 2, 2, 1, i + 1, "memory"]),
], function* resize_areas(execute, w, h, newW, newH, alpha, fail) {
    for (const m of execute(m => {
        areaMemory(m, fail);
        return [IN, OUT, w, h, newW, newH, 1, alpha, 1, 0, 1];
    })) yield [m.returned, 0];
});

proof("RESIZE", [[5, "memory"]], function* resize_prefix(execute, fail) {
    for (const m of execute(m => {
        areaMemory(m, fail);
        return [IN, OUT, 64, 6, 4, 3, 1, 0];
    })) yield [m.returned, -1];
});

// For more than 64 source rows per new one, take 64 midpoints as in Kernel.share in Spec/Resize.lean.
// A midpoint exactly on a boundary belongs to the row that begins there. Columns always use the whole area.
const rowsOfArea = (y, h, newH) => h <= 64 * newH ? sharesOf(y, h, newH) :
    many(64, i => [Math.floor(((128 * y + 2 * i + 1) * h) / (128 * newH)), Fraction.of(1, 64)]);

// The mean of the area below each new pixel, including a partial turn and rounded weights for 509 rows.
proof("RESIZE", [[3, 3, 2, 2, 1, CLOSE], [5, 4, 3, 3, 1, CLOSE], [7, 2, 4, 1, 1, CLOSE], [4, 5, 1, 2, 6, CLOSE], [9, 3, 2, 2, 7, CLOSE], [2, 131, 1, 3, 1, CLOSE], [1, 509, 1, 8, 1, 1.85],
    [1, 64, 1, 1, 1, CLOSE], [1, 65, 1, 1, 1, CLOSE], [1, 128, 1, 1, 1, CLOSE], [3, 129, 2, 2, 1, CLOSE]],
    function* resize_areas(execute, w, h, newW, newH, orientation, error) {
        const prepare = m => {
            m.pixels = opaquePixels(m, w * h);
            areaMemory(m);
            return [IN, OUT, w, h, newW, newH, orientation, 0, 0, 0, 0];
        };
        for (const m of execute(prepare)) {
            yield [m.returned, 1];
            for (const [y, x] of pairs(range(0, newH), range(0, newW))) {
                const { place: [column, row], width } = oriented(orientation, x, y, newW, newH), out = m.read(OUT + 4 * (row * width + column), 4);
                for (let c = 0; c < 3; c++) yield new Near(out[c], meanOfArea(m.pixels, w, c, sharesOf(x, w, newW), rowsOfArea(y, h, newH)), error);
                yield [out[3], 255];
            }
        }
    });

// All rows arrive, possibly in several calls. With zero stride only one copy of a group is stored.
// Each group of 32 columns that changes has the row number in the red channel of its first pixel.
const AREA_ALPHA = {
    opaque: () => 255,
    hidden: (x, y) => y % 2 && x % 3 ? 0 : 255,
    first: (x, y) => !y && !x ? 0 : 255,
    middle: (x, y, h) => y === Math.floor(h / 2) && !x ? 0 : 255,
    fade: (x, y) => y < 2 ? 255 : 255 - 100 * (x % 3),
    rise: (x, y) => y ? 255 : 255 - 100 * (x % 3),
    thin: () => 170,
    last: (x, y, h) => y === h - 1 && !x ? 0 : 255,
    translucent: x => 255 - 100 * (x % 3),
};

// A masked pixel takes its sign from the high bit of alpha. Check each known sign before using
// it to reduce the bytes and the inverse of alpha. Keep the other arithmetic for the error bounds.
function* maskedColors(out) {
    const terms = new Set(), signs = [];
    function visit(x) {
        if (!x.parts.length || terms.has(x)) return;
        terms.add(x);
        x.parts.forEach(visit);
    }
    out.forEach(visit);
    for (const test of terms) {
        if (test.kind !== Op.SLT || test.parts[0].size !== 32 || test.parts[1].value !== 0n) continue;
        const sign = simplify(Extract(31, 31, test.parts[0])).value;
        if (sign === null) continue;
        yield [oneIf(test), Number(sign)];
        signs.push([test, BoolVal(sign === 1n)]);
    }
    const known = [];
    for (const x of terms) {
        if (x.size !== 8 && !x.sort.isFloat) continue;
        const y = simplify(substitute(x, signs));
        if (y.value !== null || y.isVariable || isFloatNumber(y)) known.push([x, y]);
    }
    return out.map(x => substitute(x, known));
}

proof("RESIZE", [
    [4, 8, 2, 1, 8, "opaque"], [4, 6, 2, 1, 6, "opaque"], [3, 2, 2, 1, 2, "opaque"], [5, 5, 3, 2, 2, "opaque"],
    [4, 4, 2, 2, 4, "opaque"], [3, 2, 3, 2, 1, "opaque"], [5, 4, 2, 2, 4, "hidden"],
    [3, 9, 1, 1, 9, "first"], [3, 9, 1, 1, 9, "last"], [5, 4, 2, 2, 2, "opaque", "same"],
    [5, 4, 2, 2, 2, "hidden", "same"], [3, 4, 2, 2, 4, "translucent"], [3, 4, 2, 2, 2, "translucent", "same"],
    [4, 4, 1, 2, 2, "translucent", "same"], [4, 9, 1, 1, 9, "last"], [4, 10, 1, 1, 10, "last"],
    [4, 8, 1, 1, 8, "first"], [4, 6, 1, 1, 6, "first"], [4, 6, 1, 1, 6, "opaque", "kept"],
    [64, 5, 8, 1, 5, "opaque", "kept"], [4, 4, 2, 2, 2, "opaque", "kept"],
    [66, 4, 32, 2, 4, "opaque", "kept"], [66, 4, 32, 2, 4, "opaque", "kept same"],
    [64, 4, 8, 2, 1, "opaque", "kept"], [64, 4, 8, 2, 2, "opaque", "kept same"], [64, 4, 8, 2, 0, "opaque", "kept"],
    [1, 128, 1, 1, 128, "first"], [4, 3, 2, 1, 3, "translucent"], [3, 5, 2, 3, 2, "translucent", "same"],
    [3, 9, 2, 3, 9, "opaque", "same"], [3, 6, 2, 2, 1, "opaque", "same"], [3, 6, 2, 2, 4, "opaque", "same"],
    [64, 4, 8, 2, 0, "opaque", "kept rgb"], [64, 6, 8, 2, 1, "opaque", "kept still"],
    [64, 6, 8, 2, 3, "opaque", "kept same still"], [64, 6, 8, 2, 6, "opaque", "kept same"],
    [64, 4, 8, 2, 1, "opaque", "kept right"], [64, 4, 8, 2, 4, "opaque", "kept right"],
    [64, 12, 8, 6, 12, "opaque", "kept all"], [64, 12, 8, 6, 2, "opaque", "kept same all"],
    [64, 12, 8, 6, 1, "opaque", "kept all"], [64, 4, 8, 2, 4, "opaque", "kept still"],
    [64, 6, 4, 3, 6, "last", "kept"], [64, 6, 4, 3, 1, "first", "kept"], [64, 4, 4, 2, 2, "translucent", "kept same"],
    [64, 4, 4, 4, 4, "opaque", "kept"], [160, 4, 20, 2, 1, "opaque", "kept ends"], [160, 4, 20, 2, 4, "opaque", "kept ends"],
    [1, 10, 1, 1, 10, "last"], [4, 4, 1, 1, 4, "translucent"], [3, 3, 2, 1, 3, "translucent", "same"],
    [4, 4, 2, 2, 1, "opaque"], [8, 6, 4, 3, 3, "opaque"], [4, 4, 2, 2, 1, "translucent", "same"],
    [3, 128, 1, 1, 1, "opaque", "same"], [3, 129, 1, 2, 65, "opaque", "same"],
    [64, 6, 8, 2, 1, "opaque", "kept same"], [64, 7, 8, 3, 2, "opaque", "kept same"], [64, 6, 8, 2, 4, "opaque", "kept same"],
    [64, 6, 4, 3, 1, "translucent", "kept"], [64, 6, 4, 3, 1, "middle", "kept"], [64, 6, 4, 3, 2, "middle", "kept same"],
    [64, 8, 4, 4, 2, "middle", "kept"], [64, 14, 4, 7, 2, "translucent", "kept same"],
    [3, 4, 1, 1, 4, "translucent"], [64, 4, 4, 2, 4, "first", "kept same"],
    [64, 9, 8, 3, 9, "opaque", "kept same"], [64, 8, 8, 2, 8, "opaque", "kept still"],
    [64, 8, 8, 2, 2, "opaque", "kept still"], [64, 8, 8, 2, 3, "opaque", "kept still"],
    [128, 6, 8, 3, 2, "opaque", "kept same still"], [160, 6, 8, 3, 2, "opaque", "kept same"],
    [64, 6, 4, 3, 2, "translucent", "kept"], [64, 6, 4, 3, 2, "fade", "kept"],
    [64, 5, 4, 3, 2, "opaque", "kept"], [64, 5, 4, 3, 2, "opaque", "kept same"],
    [64, 8, 4, 4, 4, "rise", "kept same"], [1, 128, 1, 1, 128, "thin", "same"],
    [256, 6, 4, 3, 2, "opaque", "kept same still"], [160, 6, 8, 3, 2, "opaque", "kept same right"],
    [64, 6, 8, 3, 2, "first", "kept same"], [1, 96, 1, 1, 96, "thin", "same"],
], function* resize_areas(execute, w, h, newW, newH, count, kind, special = "") {
    const same = special.includes("same"), kept = special.includes("kept"), stored = same ? Math.ceil(h / count) : h;
    const moves = x => special.includes("all") || (!special.includes("still") &&
        (special.includes("ends") ? x < 32 || x >= w - 32 : special.includes("right") ? x >= 32 : x < 32));
    const alpha = kind !== "opaque" || (kept && !special.includes("rgb"));
    const rowOf = y => same ? Math.floor(y / count) : y, opacity = (x, y) => AREA_ALPHA[kind](x, y, stored);
    const prepare = m => {
        const colors = samples(m, "x", IN, 4 * w * stored);
        m.pixels = colors.map((value, i) => {
            const x = i % (4 * w) >> 2, y = Math.floor(i / (4 * w)), c = i % 4;
            if (c === 3) return byte(opacity(x, y));
            if (kept && !moves(x)) return colors[4 * x + c];
            if (kept && x % 32 === 0 && !c) return byte(y);
            return value;
        });
        m.write(IN, m.pixels);
        areaMemory(m);
        return [IN, OUT, w, h, newW, newH, 1, Number(alpha), count, Number(same), Number(kept)];
    };
    for (const m of execute(prepare)) {
        yield [m.returned, 1];
        // If row_kind skips the mask, every channel under a transparent pixel is zero on that path.
        // Substitute just the zeros that follow from the branches, including in the result of the dot product.
        const hidden = m.pixels.filter((_, i) => i % 4 !== 3 && !opacity(i % (4 * w) >> 2, Math.floor(i / (4 * w))));
        const fixed = hidden.flatMap(x => m.fixed([x]));
        for (const [y, x] of pairs(range(0, newH), range(0, newW))) {
            const pixel = m.read(OUT + 4 * (y * newW + x), 4);
            // A single visible pixel repeated over the whole image stays exactly the same.
            // Both sides are bytes. A distance strictly below one proves equality, including after rounding.
            if (same && w === 1 && stored === 1 && opacity(0, 0)) {
                for (let c = 0; c < 4; c++) yield new Near(pixel[c], new Real([[1, whole(m.pixels[c])]]), Fraction.of(255, 256));
                continue;
            }
            const out = hidden.length ? yield* maskedColors(pixel.map(x => substitute(x, fixed))) : pixel;
            const parts = pairs(sharesOf(x, w, newW), rowsOfArea(y, h, newH)).map(([[j, a], [k, b]]) => {
                const row = rowOf(k);
                return [a.mul(b).mul(Fraction.of(opacity(j, row), 255)), 4 * (row * w + j)];
            });
            const alpha = parts.reduce((sum, [share]) => sum.add(share), Fraction.of(0));
            const rounded = ["translucent", "fade", "rise"].includes(kind);
            const opacityOfPixel = new Near(out[3], new Real([], alpha.mul(255)), rounded ? 0.52 : CLOSE);
            yield opacityOfPixel;
            for (let c = 0; c < 3; c++) {
                if (alpha.eq(0)) yield [out[c], 0];
                else {
                    const mean = new Real(parts.filter(([a]) => a.gt(0)).map(([a, at]) => [a.div(alpha), whole(m.pixels[at + c])]));
                    yield new Near(out[c], mean, rounded ? 0.6 : CLOSE, { where: opacityOfPixel });
                    yield Or(out[3].ne(0), out[c].eq(0));
                }
            }
        }
    }
});

// Neither way of choosing part of a picture can read pixels if the result has a longer side.
proof("RESIZE", [[8, 4, 9, 2]], function* resize_prefix(execute, w, h, newW, newH) {
    for (const m of execute(() => [IN, OUT, w, h, newW, newH, 1, 0])) {
        yield [m.returned, -1];
        yield [m.read(LAST, 1, 32)[0], LAST + 16];
    }
});

proof("RESIZE", [[8, 4, 8, 5]], function* resize_patch(execute, w, h, newW, newH) {
    for (const m of execute(() => [IN, OUT, w, h, newW, newH, MORE])) {
        yield [m.returned, 0];
        yield [m.read(LAST, 1, 32)[0], LAST + 16];
    }
});

// For 255 rows reduced to 97, the first three totals are 252, 253 and 252. With a
// transparent first row the first total has the opposite sign. Every visible row
// has the same colors, so the values in those columns are independent of rounding.
proof("RESIZE", [[8, 0], [8, 1], [14, 0, 1]], function* resize_prefix(execute, count, clear, same = 0) {
    const w = 64, h = 255, newW = 4, newH = 97, done = Math.floor(count * newH / h);
    const prepare = m => {
        m.row = samples(m, "x", IN, 4 * w).map((x, i) => i % 4 === 3 ? byte(255) : x);
        for (let y = 0; y < (same ? 1 : count); y++) m.write(IN + 4 * w * y, clear && !y ? m.row.map(() => byte(0)) : m.row);
        m.before = samples(m, "old", OUT, 4 * newW * newH);
        areaMemory(m);
        return [IN, OUT, w, h, newW, newH, count, same];
    };
    for (const m of execute(prepare)) {
        yield [m.returned, done];
        const next = 4 * newW * done;
        yield* zip(m.read(OUT + next, m.before.length - next), m.before.slice(next));
        for (const [y, x] of pairs(range(0, done), range(0, newW))) {
            const out = m.read(OUT + 4 * (y * newW + x), 4);
            const alpha = clear && !y ? 255 * (h - newH) / h : 255;
            yield [out[3], alpha];
            for (let c = 0; c < 3; c++) yield new Near(out[c], meanOfArea(m.row, w, c, sharesOf(x, w, newW), [[0, Fraction.of(1)]]), CLOSE);
        }
    }
});

// Replace a transparent rectangle by colors with the same nonzero alpha. Choose whole groups of new columns, so the bounds of the change
// are exact. No other byte of the old picture may change.
proof("RESIZE", [
    [16, 6, 8, 2, 8, 3, 8, 3], [16, 6, 8, 2, 0, 0, 8, 6], [16, 4, 8, 2, 0, 2, 8, 2],
    [8, 4, 8, 4, 4, 1, 4, 2], [16, 6, 8, 2, 0, 0, 0, 0], [16, 6, 8, 2, 0, 0, 8, 0],
    [16, 6, 8, 2, 8, 3, 8, 3, 170],
], function* resize_patch(execute, w, h, newW, newH, left, top, width, height, alpha = 255) {
    const change = width && height ? [left * newW / w, top * newH / h, width * newW / w, height * newH / h] : [0, 0, 0, 0];
    const [a, b, dx, dy] = change, changed = (x, y) => x >= a && x < a + dx && y >= b && y < b + dy;
    const prepare = m => {
        m.pixels = samples(m, "x", IN, 4 * w * h).map((v, i) => i % 4 === 3 ? byte(alpha) : v);
        m.write(IN, m.pixels);
        m.old = samples(m, "old", OUT, 4 * newW * newH).map((v, i) =>
            i % 4 === 3 && changed((i >> 2) % newW, Math.floor(i / (4 * newW))) ? byte(0) : v);
        m.write(OUT, m.old);
        m.write(MORE, [left, top, width, height], 32);
        areaMemory(m);
        return [IN, OUT, w, h, newW, newH, MORE];
    };
    for (const m of execute(prepare)) {
        yield [m.returned, 1];
        yield* zip(m.read(MORE, 4, 32), change);
        for (const [y, x] of pairs(range(0, newH), range(0, newW))) {
            const at = 4 * (y * newW + x), out = m.read(OUT + at, 4);
            if (!changed(x, y)) yield* zip(out, m.old.slice(at, at + 4));
            else {
                for (let c = 0; c < 3; c++) yield new Near(out[c], meanOfArea(m.pixels, w, c, sharesOf(x, w, newW), sharesOf(y, h, newH)), alpha === 255 ? CLOSE : 0.52);
                yield [out[3], alpha];
            }
        }
    }
});

// Weights repeat after a number of new samples, for source samples which are further away. The kernel of a sample at the edge of the
// picture begins at another place.
proof("RESIZE", [[1, 4], [2, 4], [6, 4], [9, 4], [2, 2]], function* resize_repeated(execute, each, i) {
    const [period, shift, to] = [3, 7, 8], at = k => IN + 8 * (k * each);
    const prepare = m => {
        m.start = m.unknown("start", 16);
        m.start = m.first = ZeroExt(16, m.start);
        m.old = i < period ? [] : samples(m, "x", at(i - period), 2 * each, 32);
        m.scratch(at(i), 8 * each);
        return [IN, i, m.first, each, period, shift, to];
    };
    for (const m of execute(prepare)) {
        yield [m.returned, i < period ? 0 : oneIf(And(m.first.gt(shift), m.old[0].eq(m.first.sub(shift))))];
        if (Number(m.returned) === 1) yield* zip(m.read(at(i), 2 * each, 32), m.old.map((x, k) => k % 2 ? x : x.add(shift)));
    }
});

/* ---- Resizer for animations: shrink.c ----
 *
 * All pixels are opaque or zero here. So a sum of colors is never larger than the one of alphas. */

/** The four bytes of a pixel as one number */
const pixelOf = x => Concat(x.toReversed());

/** Two pixels that are the same */
const same = () => [word(0), word(0)];

/** The marks of a row with these new and old pixels */
const wordsOfMarks = pairs => inGroups([...pairs, ...many(upTo(pairs.length, 16), same)]);

/** The marks for pixels from x on come to those that are there. */
const moreMarks = (m, x, pairs) => zip(m.read(LAST, m.marks.length, 16), m.marks, wordsOfMarks([...many(x, same), ...pairs])).map(([result, old, now]) => [result, old.or(now)]);

proof("CANVAS", [[0, 0, 9, 1], [1, 0, 6, 2], [2, 1, 3, 2], [0, 1, 4, 1], [0, 0, 0, 0], [3, 1, 0, 2]], function* shrink_copy(execute, x, y, columns, rows) {
    const w = 9, h = 3;
    const prepare = m => {
        m.now = samples(m, "x", IN, w * h, 32);
        m.old = samples(m, "old", OUT, w * h, 32);
        return [IN, OUT, w, x, y, columns, rows, LAST];
    };
    for (const m of execute(prepare)) {
        const places = pairs(range(y, y + rows), range(x, x + columns)).map(([k, i]) => k * w + i);
        // Transparent pixels lose their colors.
        const now = m.now.map(x => If(UGT(x, 0xffffff), x, 0));
        yield* m.read(OUT, w * h, 32).map((result, i) => [result, places.includes(i) ? now[i] : m.old[i]]);
        yield* surrounding(m.read(LAST, 4, 32), places.map(i => [i % w, Math.floor(i / w), now[i].ne(m.old[i])]));
    }
});

// Words without marks in one or two rows. The first one is known to have none.
proof("CANVAS", [[176, 2, 0], [304, 1, 0], [176, 1, 2], [170, 2, 9], [1, 1, 0]], function* shrink_unmarked(execute, w, rows, from) {
    const words = Math.ceil(w / 16);
    const prepare = m => {
        m.marks = samples(m, "mark", IN, words * rows, 16);
        return [IN, w, rows, from];
    };
    for (const m of execute(prepare)) {
        const marked = range(0, words).map(i => Or(m.marks.filter((_, k) => k % words === i).map(x => x.ne(0))));
        yield [m.returned, range(from + 1, words).reduceRight((after, i) => If(marked[i], word(i - 1), after), word(words - 1))];
    }
});

/** The means of 2 × 2 of 8 × 2 pixels, as their bytes */
const meansOfGroup = pixels => many(4, i => {
    const middle = LANES.avgr_u, [a, b, c, d] = [0, 1, 8, 9].map(k => parts(pixels[2 * i + k]));
    return range(0, 4).map(k => middle(middle(a[k], c[k]), middle(b[k], d[k])));
});

/** A vector as four numbers */
const lanesOfVector = vector => many(4, k => pixelOf(vector.slice(4 * k, 4 * k + 4).map(x => term(join([x]), 8))));

/** What is_seen() gets for a step, see Limits in shrink.c */
function limitsOfStep(step) {
    const each = (step >> 2) * 8192, pairs = step * 4096, bytes = Math.min(255, Math.floor(each / 7196));
    return [...many(4, () => each), ...many(4, () => pairs), Math.floor(step / 3) * 8192, pairs, pairs, 2 ** 31 - 1, ...many(4, () => bytes * 0x1010101), ...many(4, () => Math.floor(Math.floor(step / 3) / 3) + 1 << 8)];
}

/** A group of 8 × 2 pixels for an example: all are equal, differ too little, only in what is transparent, only in their color, only in their
 * brightness, in any way, in their color as a whole, a lot in their brightness and a bit in their color, everywhere by the same few levels, red
 * and green of the same brightness change places, and every other pixel is faint, it's only in blue and red that nobody sees, or a few pixels are
 * a bit too blue. Returns the new and the old value of pixel i. */
function someChange(step) {
    const bluer = Math.ceil(step / 22), tooBlue = Math.min(255, Math.floor((step >> 2) * 8192 / 3598) + 1), kind = random.some(12), faint = random.one([0x01000000, 0x80000000, 0xfe000000, 0xff000000]), few = random.between(1, 8), any = bits => random.some(2 ** bits);
    return i => {
        const value = any(kind === 2 ? 24 : 32), gray = 0xff000000 + (value & 0xfe) * 0x10101, middle = 0xff404040 + (value & 0x3f) * 0x10101;
        return [[value, value], [gray, gray + (random.often(10) ? 0x10101 : 0)], [value, any(24)], [value - value % 256, value - value % 256 + (random.often(20) ? Math.ceil(step / 4) : 0)], [gray, 0xff000000 + any(8) * 0x10101], [value, any(32)], [middle - bluer, middle + bluer], [middle, middle + 0x404041], [middle, middle + few * 0x10101],
            [i & 1 ? 0xff0000 + faint : 0xff008200, i & 1 ? 0x008200 + faint : 0xffff0000], [any(24), any(8) * 0x10001],
            [gray - (value & 0xfe), gray - (value & 0xfe) + (random.often(20) ? tooBlue : 0)]][kind];
    };
}

// Nobody sees the change of 8 × 2 pixels if everything is within its limit: the alpha of each pixel stays, and the green of the means of
// 2 × 2 pixels, the brightness and both colors of each pixel, and those of 2 × 2 and of all pixels together change only a bit. This is a question
// for each limit, because all of them together are too hard: if the answer is no, it holds, and if it's yes, one doesn't.
proof("CANVAS", inParts(5, [4, 7, 23, 283].map(step => [step])), function* shrink_seen(execute, step) {
    const VIDEO = [[802, 4130, 2104], [3598, -2384, -1214], [-585, -3013, 3598]];
    const prepare = m => {
        [m.now, m.old] = [["x", IN], ["old", ABOVE]].map(([name, address]) => samples(m, name, address, 16, 32));
        m.choose = () => {
            const change = someChange(step);
            return Object.fromEntries(many(16, change).flatMap(([a, b], i) => [[`x${i}`, a], [`old${i}`, b]]));
        };
        return [IN, ABOVE, step];
    };
    for (const m of execute(prepare)) {
        const [now, old] = [m.now, m.old].map(all => all.map(parts)), isSeen = m.returned.ne(0);
        const [greens, olds] = [m.now, m.old].map(all => meansOfGroup(all).map(([, green]) => Concat(byte(0), byte(0), green, byte(0)))), changes = zip(greens, olds).map(([a, b]) => a.sub(b));
        const inOrder = ([a, b, c, d]) => a.add(c).add(b.add(d));
        // How far some pixels together are from the old ones: their blue, green and red, and then the largest one of brightness and both colors
        const total = list => list.reduce((a, b) => a.add(b)), away = list => [0, 1, 2].map(k => total(list.map(i => whole(now[i][k]))).sub(total(list.map(i => whole(old[i][k])))));
        const levels = ([blue, green, red]) => VIDEO.map(([b, g, r]) => absolute(blue.mul(b).add(red.mul(r)).add(green.mul(g)))), largest = list => list.reduce((most, x) => LANES.max_s(most, x));
        // Four bytes change by up to 1020, and 16 by up to 4080. With that, their sums can't be negative.
        // The order of the last sum isn't one of the code, and neither is that of `farthest`: a cut doesn't replace what is a part of itself.
        const fours = many(4, i => [0, 1, 8, 9].map(k => 2 * i + k)), positive = fours.map(list => away(list).map(x => x.add(1020))), four = positive.map(list => list.map(x => x.sub(1020)));
        const higher = many(3, k => total(four.map(list => list[k])).add(4080)), all = higher.map(x => x.sub(4080)), [light, ...tones] = levels(all);
        // Brightness and both colors have the same limit for each pixel, and another one for 2 × 2 pixels, which also holds for the sums of the colors.
        // If no byte of a pixel changes by more than `close`, its brightness and colors are within their limit: that needs no solver.
        const each = (step >> 2) * 8192, close = Math.floor(each / 7196), farthest = many(16, i => [0, 1, 2].map(k => whole(now[i][k]).add(255).sub(whole(old[i][k])))), pixels = farthest.map(list => list.map(x => x.sub(255)));
        const isClose = i => And(pixels[i].map(x => absolute(x).le(close))), most = pixels.map(x => largest(levels(x))), within = most.map(x => x.le(each));
        if (VIDEO.some(weights => weights.reduce((sum, x) => sum + Math.abs(x), 0) * close > each)) throw new Error("a pixel whose bytes are close can be too far");
        const alphas = zip(now, old).map(([p, q]) => p[3].eq(q[3])), means = changes.map(x => LANES.max_s(absolute(x), absolute(inOrder(changes))).le(Math.floor(Math.floor(step / 3) / 3) + 1 << 8));
        const sums = [...four.map(x => largest(levels(x)).le(step * 4096)), ...tones.map(x => x.le(step * 4096)), light.le(Math.floor(step / 3) * 8192)];
        const cut = (terms, range = {}) => terms.map(term => ({ term, ...range }));
        // The code adds two bytes of a pixel at once in 16 bits, and takes the upper one away from the sum.
        const lane = (p, k) => ZeroExt(8, p[k]).add(ZeroExt(8, p[k + 1]).mul(256)), upper = (list, k) => total(list.map(i => ZeroExt(8, now[i][k]))).sub(total(list.map(i => ZeroExt(8, old[i][k]))));
        const cuts = [cut([now, old].flatMap(pixels => pixels.flatMap(p => [0, 2].map(k => lane(p, k))))), cut(fours.flatMap(list => [1, 3].map(k => upper(list, k).mul(256)))),
            cut(four.flat().map(x => Extract(15, 0, x))), cut(four.flat()), cut(positive.flat(), { low: 0, high: 2040 }), cut(all), cut(higher, { low: 0, high: 8160 })];
        // The same for each pixel: a part of it changes by up to 255. In the end, only the largest change of each one counts, whatever it is.
        const single = [cut(pixels.flat()), cut(farthest.flat(), { low: 0, high: 510 }), cut(most, { low: 0, high: 2 ** 32 - 1 })];
        const always = simplify(m.returned).value;
        if (always === 1n) {
            // The code has asked for the reasons in this order, and the last one is right. That is enough, and all of them would be too hard.
            const [reasons, steps] = [[alphas], [means], [sums, cuts]][m.path.length - 1];
            yield [Not(And(reasons)), BoolVal(true), steps];
        } else {
            for (const limit of [...alphas, ...means]) yield limit;
            if (always === 0n) yield* range(0, 16).map(isClose);
            else {
                for (const limit of within) yield [Or(isSeen, limit), BoolVal(true), single];
                yield [Or(Not(isSeen), Not(And(within))), BoolVal(true), single];
            }
            for (const limit of sums) yield [limit, BoolVal(true), cuts];
        }
        yield ULE(m.returned, 1);
    }
});

// Only pixels of the rectangle can differ. Its rows get marks for those that do.
// Groups of 8 × 2 pixels stay as they are if nobody sees a difference: shrink_seen() says when. Here, the answer can be anything, but the question
// has to be about the right pixels, and nobody asks if they are equal. The last pixels go on behind the canvas. In some cases, the rectangle is the
// whole canvas, and `only` this pixel differs, or these. Others have rows without columns. In some of them, marks say where the canvas changed.
// Groups without any stay as they are. If `given` is 1, only the group with that pixel can have some, and if it's 2, all have them. Then,
// and in the last two, pixels that stay have a known color. Some of the others have no row above and below, or both. The last two have
// eight words of marks in a row, or nine, where the code takes eight at once and the last ones overlap.
// The result is one if some of the new pixels aren't opaque. If one of 2 × 2 pixels changes and their tints weren't about
// the same, all of them get marks. Where the tint is on another level and more than a quarter of a level away, or their alpha changes,
// or one isn't opaque, the groups of 2 × 2 pixels next to them get marks, too. A small step has finer levels.
proof("CANVAS", [[17, 1, 2, 1, 23], [5, 2, 2, 1, 7], [18, 2, 1, 1, 23], [8, 2, 8, 1, 283], [6, 0, 4, 1, 4, 7], [0, 0, 19, 3, 7, 47], [0, 0, 0, 3, 4], [8, 0, 0, 3, 4], [0, 0, 0, 0, 4], [0, 0, 19, 3, 7, 47, 1], [8, 0, 0, 3, 4, 47, 1], [8, 0, 8, 1, 11, 9, 0, 1], [0, 0, 16, 1, 11, 9, 1, 1], [0, 0, 16, 2, 4, 9, 1, 2], [0, 0, 8, 4, 4, 4, 0, 4], [8, 0, 8, 2, 4, 12, 2, 2],
    // Propagation to a final pair of rows, over two vectors of marks and then zero, one or four more words.
    ...[256, 257, 320].map(w => [248, 0, 8, 2, 4, 255, 0, 4, w]),
    [248, 0, 8, 2, 4, 255, 0, 3, 256], // One last row, so both destinations coincide.
    ...inParts(4, [[8, 2, 8, 2, 4, 47, 0, 4]]),
    ...inParts(8, [[0, 0, 8, 2, 23], [0, 0, 16, 2, 4, [4, 12], 2, 2], [0, 0, 12, 2, 4, [4, 12], 2, 2], [8, 0, 16, 2, 4, [15, 16], 0, 2, 120], [120, 0, 9, 4, 4, [127, 386], 0, 4, 129]])], function* shrink_marks(execute, x, y, columns, rows, step, only = -1, given = 0, h = 3, w = 19) {
    const words = Math.ceil(w / 16);
    // Transparent pixels have no colors, see mark_update().
    const seen = x => If(UGT(x, 0xffffff), x, 0), differs = i => only < 0 ? i % w >= x && i % w < x + columns && Math.floor(i / w) >= y && Math.floor(i / w) < y + rows : [only].flat().includes(i);
    const prepare = m => {
        // Two groups have too many ways for the solver if all pixels are unknown.
        const isKnown = i => (given === 2 || w > 19) && !differs(i);
        m.now = many(w * h, i => isKnown(i) ? word(0xff406080) : seen(m.unknown(`x${i}`, 32)));
        m.write(IN, m.now, 32);
        m.old = m.now.map((now, i) => differs(i) ? seen(m.unknown(`old${i}`, 32)) : now);
        m.write(OUT, m.old, 32);
        m.asked = [];
        m.replaced.is_seen = (limits, now, old, bits, means, before) => {
            const answer = m.unknown(`answer${m.asked.length}`, 1);
            m.asked.push({ answer, vectors: [m.read(limits, 20, 32), m.read(now, 16, 32), m.read(old, 16, 32), ...[bits, means, before].map(lanesOfVector)] });
            return ZeroExt(31, answer);
        };
        m.marks = samples(m, "mark", LAST, words * h, 16);
        m.choose = () => {
            const changes = many(Math.ceil(w / 8), () => someChange(step));
            return Object.fromEntries(m.now.flatMap((_, i) => { const [a, b] = changes[i % w >> 3](i); return [[`x${i}`, a], [`old${i}`, b]]; }));
        };
        const group = Math.floor(only / w) * words * 2 + (only % w >> 3);
        m.changed = many(2 * words * h, i => given > 1 ? byte(255) : given && i === group ? m.unknown("changed", 8) : byte(0));
        if (given) m.write(ABOVE, m.changed, 8);
        return [IN, given ? ABOVE : 0, OUT, w, h, x, y, columns, rows, step, LAST];
    };
    for (const m of execute(prepare)) {
        const after = m.read(OUT, w * h, 32), others = new Set(range(0, w * h)), different = many(w * h, () => BoolVal(false)), tinted = [...different], filled = [...different], clear = [];
        let count = 0;
        for (const top of rows ? range(y & ~1, y + rows, 2) : []) for (const left of range(x & ~7, x + columns, 8)) {
            const at = many(16, i => Math.min(top + (i >> 3), h - 1) * w + Math.min(left + i % 8, w - 1));
            const [now, old] = [m.now, m.old].map(all => at.map(i => all[i]));
            const isMarked = given ? Or([at[0], at[8]].map(i => m.changed[Math.floor(i / w) * words * 2 + (i % w >> 3)].ne(0))) : BoolVal(true);
            const middle = LANES.avgr_u, [means, before] = [now, old].map(meansOfGroup);
            // This way through the code either asks about this group, or it has no mark or doesn't change.
            const isOpen = And(isMarked, Or(zip(now, old).map(([a, b]) => a.ne(b)))), places = [...new Set(at)];
            const question = isCertain(m, isOpen) ? m.asked[count++] : null, isNew = question ? question.answer.eq(1) : BoolVal(false);
            if (question) {
                const xors = zip(now, old).map(([a, b]) => a.xor(b)), bits = many(4, k => [0, 4, 8, 12].map(i => xors[i + k]).reduce((a, b) => a.or(b)));
                yield* zip(question.vectors.flat(), [limitsOfStep(step).map(word), now, old, bits, means.map(pixelOf), before.map(pixelOf)].flat());
            } else yield Not(isOpen);
            yield* places.map(i => [after[i], If(isNew, m.now[i], m.old[i])]);
            clear.push(And(isNew, Or(places.map(i => Not(UGT(m.now[i], 0xfeffffff))))));
            for (const i of places) {
                others.delete(i);
                different[i] = And(isNew, m.now[i].ne(m.old[i]));
            }
            const bits = step <= 10 ? 2 : step <= 40 ? 3 : 4;
            const tints = ([blue, green, red]) => [blue, red].map(x => LANES.add_sat_u(middle(x, green.not()), byte(2 ** bits / 2))), apart = (a, b) => If(UGT(a, b), a.sub(b), b.sub(a)), farther = (a, b) => And(Extract(7, bits, a).ne(Extract(7, bits, b)), UGT(apart(a, b), 2 ** bits / 4));
            const otherTint = (a, b) => Or(middle(a[3], byte(255)).ne(middle(b[3], byte(255))), ...zip(tints(a), tints(b)).map(([x, y]) => farther(x, y)));
            for (const i of range(0, Math.min(4, Math.ceil((w - left) / 2)))) {
                const four = [0, 1, 8, 9].map(k => at[2 * i + k]), anyChange = And(Or(four.map(k => Not(UGT(m.now[k], 0xfeffffff)))), Or(four.map(k => m.now[k].ne(m.old[k]))));
                const other = And(isNew, Or(otherTint(means[i], before[i]), anyChange));
                const uneven = four.flatMap(k => zip(tints(parts(m.old[k])), tints(before[i])).map(([a, b]) => UGT(apart(a, b), Math.min(255, Math.floor(step / 2))))), fills = And(Or(four.map(k => different[k])), Or(uneven));
                for (const k of four) [tinted[k], filled[k]] = [other, fills];
            }
        }
        yield [word(count), word(m.asked.length)];
        yield* [...others].map(i => [after[i], m.old[i]]);
        yield [m.returned, oneIf(Or(clear))];
        // Around a changed color, all of the 2 × 2 pixels next to it get marks.
        const reached = (row, column) => Or(different[row * w + column], filled[row * w + column], ...pairs([-2, 0, 2], [-2, 0, 2]).map(([k, i]) => [(row & ~1) + k, (column & ~1) + i])
            .filter(([k, i]) => k >= 0 && k < h && i >= 0 && i < w).map(([k, i]) => tinted[k * w + i]));
        for (const row of range(0, h)) {
            const inside = row >= (y & ~1) - 2 && row <= (rows ? y + rows + (y + rows & 1) : y & ~1) + 1, all = a => a.slice(row * words, row * words + words);
            yield* zip(all(m.read(LAST, words * h, 16)), inside ? many(words, i => bitsOf(many(16, k => 16 * i + k < w ? reached(row, 16 * i + k) : BoolVal(false)))) : all(m.marks));
        }
    }
});

/** An opaque pixel or none, with the condition that it is opaque */
const seenOrNot = (m, name) => {
    const seen = m.unknown(`seen_${name}`, 1).eq(1);
    return [If(seen, Concat(byte(255), m.unknown(name, 24)), 0), seen];
};

/** The mean color of the opaque ones of four pixels, and their share. Both are the nearest numbers. m.rows has the pixels of both rows. */
function* halves(m, x, end) {
    const out = m.read(OUT + 4 * x, end - x, 32);
    for (const [i, result] of out.entries()) {
        const pixels = m.rows.flatMap(row => row.slice(2 * i, 2 * i + 2)), count = Sum(pixels.map(([, seen]) => oneIf(seen))), [b, g, r, alpha] = parts(result).map(whole);
        for (const [c, color] of [b, g, r].entries()) {
            const distance = count.mul(color).sub(Sum(pixels.map(([p]) => whole(parts(p)[c]))));
            yield If(count.eq(0), color.eq(0), And(count.neg().le(distance.mul(2)), distance.mul(2).le(count)));
        }
        yield within(alpha.mul(4).sub(count.mul(255)), -2, 2);
    }
    yield* moreMarks(m, x, zip(out, m.old));
}

proof("CANVAS", [[0, 4], [4, 8], [0, 8], [0, 1], [0, 6], [4, 7]], function* shrink_half(execute, x, end) {
    const w = 2 * end + 2;
    const prepare = m => {
        m.rows = [["a", IN], ["b", IN + 4 * w]].map(([name, start]) => {
            const row = range(2 * x, 2 * end).map(i => seenOrNot(m, `${name}${i}`));
            m.write(start + 8 * x, row.map(([pixel]) => pixel), 32);
            return row;
        });
        m.old = samples(m, "old", OUT + 4 * x, end - x, 32);
        m.marks = samples(m, "mark", LAST, Math.ceil(end / 16), 16);
        return [IN, w, OUT, x, end, LAST];
    };
    for (const m of execute(prepare)) yield* halves(m, x, end);
});

// Any four indices give their colors.
proof("CANVAS", [[0], [5]], function* shrink_colors(execute, at) {
    const prepare = m => {
        m.colors = samples(m, "color", MORE, 256, 32);
        m.indices = samples(m, "index", IN + at, 4);
        leave(m, "shrink_palette");
        return [IN, at, MORE, OUT];
    };
    for (const m of execute(prepare)) yield* zip(m.read(OUT, 4, 32), m.indices.map(i => chosen(i, m.colors)));
});

// The same as shrink_half() for indices, whose rows follow each other without a gap. Here, these are numbers, and each pixel has a color of its own.
// z3 can't decide this for any indices, but shrink_colors() is about those.
proof("CANVAS", [[0, 4], [4, 8], [0, 8], [0, 1], [0, 6], [4, 7]], function* shrink_half_indices(execute, x, end) {
    const w = 2 * end + 2, count = 2 * (end - x);
    const prepare = m => {
        const colors = many(256, i => seenOrNot(m, `color${i}`));
        m.write(MORE, colors.map(([pixel]) => pixel), 32);
        m.rows = [0, 1].map(y => {
            const indices = many(count, i => 255 - 37 * (count * y + i) & 255);
            m.write(IN + y * w + 2 * x, indices);
            return indices.map(i => colors[i]);
        });
        m.old = samples(m, "old", OUT + 4 * x, end - x, 32);
        m.marks = samples(m, "mark", LAST, Math.ceil(end / 16), 16);
        leave(m, "shrink_palette");
        return [IN, MORE, w, OUT, x, end, LAST];
    };
    for (const m of execute(prepare)) yield* halves(m, x, end);
});

// The same sums as in resize_add(), of one row
proof("CANVAS", [[0], [1]], function* shrink_add(execute, first) {
    for (const n of [0, 4, 8]) {
        const prepare = m => {
            m.row = samples(m, "a", IN, 4 * n);
            m.weight = m.unknown("w", 16);
            m.sums = firstSums(m, 4 * n, first);
            return [IN, ZeroExt(16, m.weight), OUT, n, first];
        };
        for (const m of execute(prepare)) for (const [result, before, a] of zip(m.read(OUT, 4 * n, 16), m.sums, m.row)) yield [result, before.add(m.weight.mul(ZeroExt(8, a)))];
    }
});

// Like resize_finish(), for some pixels of a row
proof("CANVAS", [[1, 0, 8], [1, 4, 6], [1, 0, 1], [2, 0, 5], [3, 0, 5], [4, 0, 5], [5, 0, 5]],
    relies("shrink.c", "COLUMNS_MOST = 1 << 14, ROWS_MOST = 257"),
    relies("test/weights.c", "if (sum < 1 || sum > most || (exact && sum != areas_sum(&axis)))"),
    function* shrink_finish(execute, each, x, end) {
        const w = end + 3;
        const prepare = m => {
            m.table = pairsOf(m, each, padded(w), false);
            m.sums = many(4 * (2 * each + 6), i => m.unknown(`sum${i}`, 16));
            m.write(IN, m.sums.map(value => value.xor(TOP)), 16);
            m.old = samples(m, "old", OUT + 4 * x, end - x, 32);
            m.marks = samples(m, "mark", LAST, Math.ceil(end / 16), 16);
            m.down = ZeroExt(23, m.unknown("down", 9));
            m.across = Sum(m.weights);
            m.assumed = [within(m.down, 1, OPAQUE_MOST), within(m.across, 1, 1 << 14)];
            m.assumed.push(...m.sums.map((value, i) => whole(value).le(i % 4 === 3 ? m.down.mul(255) : whole(m.sums[i | 3]))));
            m.choose = () => {
                const down = random.between(1, 257), total = random.between(1, 1 << 14);
                const sums = many(2 * each + 6, () => {
                    const alpha = random.one([0, 255 * down, 255 * random.between(0, down)]);
                    return [...many(3, () => random.one([0, alpha, random.between(0, alpha)])), alpha];
                });
                return { down, ...namedValues("w", someWeights(2 * each, total)), ...namedValues("sum", sums.flat()) };
            };
            return [IN, ABOVE, each, m.across, m.down, OUT, x, end, w, LAST];
        };
        for (const m of execute(prepare)) {
            for (const i of range(x, end)) {
                const out = m.read(OUT + 4 * i, 4), sums = many(4, c => new Weighted(m.table[i].map(([weight, at]) => [weight, whole(m.sums[4 * at + c])]), 1 << 14));
                const all = new Weighted(m.table[i].map(([weight]) => [weight, m.down]), 1 << 14);
                yield* meanColor(out, new Near(out[3], new Real([[1, new Share(1, sums[3], all, 255)]]), CLOSE), sums.slice(0, 3), sums[3]);
            }
            yield* moreMarks(m, x, zip(m.read(OUT + 4 * x, end - x, 32), m.old));
        }
    });

// Three or four pairs with total weight 16. For opaque pixels both scale factors are exactly 1/16.
// Check four pixels together and one by itself. Errors are multiples of 1/16, so CLOSE excludes anything over 1/2.
proof("CANVAS", [[3], [4]], function* shrink_finish(execute, each) {
    const weights = each === 3 ? [1, 2, 3, 4, 5, 1] : [1, 2, 3, 4, 1, 2, 1, 2], end = 5;
    const prepare = m => {
        m.colors = many(2 * each + end - 1, x => many(3, c => m.unknown(`x${4 * x + c}`, 8)));
        m.write(IN, m.colors.flatMap(rgb => [...rgb.map(value => ZeroExt(8, value).xor(TOP)), TOP + 255]), 16);
        for (let x = 0; x < end; x++) for (let j = 0; j < each; j++) {
            const at = ABOVE + 8 * (x * each + j);
            m.write(at, [8 * (x + 2 * j)], 32);
            m.write(at + 4, weights.slice(2 * j, 2 * j + 2), 16);
        }
        m.old = samples(m, "old", OUT, end, 32);
        m.marks = samples(m, "mark", LAST, 1, 16);
        return [IN, ABOVE, each, 16, 1, OUT, 0, end, end, LAST];
    };
    for (const m of execute(prepare)) {
        for (const [i, value] of m.read(OUT, 4 * end).entries()) {
            if (i % 4 === 3) yield [value, 255];
            else yield new Near(value, new Real(weights.map((weight, j) => [Fraction.of(weight, 16), whole(m.colors[(i >> 2) + j][i % 4])])), CLOSE);
        }
        yield* moreMarks(m, 0, zip(m.read(OUT, end, 32), m.old));
    }
});

// Empty sides, too many samples or an enlargement refuse the reduction before it reads pixels.
proof("CANVAS", [
    [1, 1, 0, 1], [1, 1, 1, 0], [8193, 1, 1, 1], [1, 8193, 1, 1], [1, 1, 2, 1], [1, 1, 1, 2],
], function* shrink_areas(execute, w, h, newW, newH) {
    const prepare = m => {
        m.write(MORE, [0, 0, 0, 0], 32);
        return [IN, OUT, w, h, newW, newH, MORE, ABOVE, MORE + 16, 0, 0];
    };
    for (const m of execute(prepare)) {
        yield [m.returned, 0];
        yield [m.read(LAST, 1, 32)[0], LAST + 16]; // all_free() and no allocation
    }
});

// The sums of one to four source rows at a time, including the last group after one or two full ones.
// Use distinct weights. A zero can skip a pair or put the next group boundary inside a pair.
proof("CANVAS", pairs([4, 5], [
    [1, 0], [1, 2, 0, 0], [1, 2, 3, 0], [1, 2, 3, 4],
    [1, 2, 3, 4, 5, 0], [1, 2, 3, 4, 5, 6], [1, 2, 3, 4, 5, 6, 7, 0], [1, 2, 3, 4, 5, 6, 7, 8],
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 0], [1, 2, 0, 3, 4, 5, 6, 7, 8, 9],
]), function* shrink_areas(execute, w, weights) {
    const h = weights.length, total = weights.reduce((a, b) => a + b);
    const down = weights.flatMap((a, y) => a ? [[y, Fraction.of(a, total)]] : []);
    const prepare = m => {
        m.pixels = opaquePixels(m, w * h, 16);
        m.old = samples(m, "old", OUT, w, 32);
        for (let y = 0; y < h; y += 2) {
            m.write(ABOVE + 4 * y, [y], 32);
            m.write(ABOVE + 4 * y + 4, weights.slice(y, y + 2), 16);
        }
        m.write(MORE, [0, 0, w, h], 32);
        m.write(MORE + 64, Array(h).fill((1 << w) - 1), 16);
        // A load of the last column takes a second pixel with weight zero. A final store can also pad a vector.
        m.margin(MORE + 128 + 8 * w, 8);
        m.scratch(MORE + 128 + 8 * w, 8 * (padded(w) - w));
        m.scratch(LAST, 0x4010);
        return [IN, OUT, w, h, w, 1, MORE, MORE + 64, MORE + 16, ABOVE, MORE + 128];
    };
    for (const m of execute(prepare)) {
        yield [m.returned, 1];
        for (const [i, value] of m.read(MORE + 128, 4 * w, 16).entries()) {
            const sum = i % 4 === 3 ? 255 * total : Sum(weights.map((a, y) => ZeroExt(8, m.pixels[4 * w * y + i]).mul(a)));
            yield [value.xor(TOP), sum];
        }
        for (const [i, value] of m.read(OUT, 4 * w).entries()) {
            if (i % 4 === 3) yield [value, 255];
            else yield new Near(value, meanOfArea(m.pixels, w, i % 4, [[i >> 2, Fraction.of(1)]], down), CLOSE);
        }
        yield* zip(m.read(MORE + 16, 1, 16), wordsOfMarks(zip(m.read(OUT, w, 32), m.old)));
    }
});

// All new pixels which are at least partly above a pixel with a mark, and more on both sides, which make their columns
// multiples of four. The marks fill a rectangle, or are separate pixels with whole unmarked words between them.
proof("CANVAS", [
    [5, 3, 3, 2, 0, 0, 5, 3], [13, 4, 11, 3, 6, 1, 2, 1], [7, 5, 6, 2, 6, 4, 1, 1],
    [39, 2, 27, 1, 36, 1, 2, 1], [39, 1, 20, 1, 0, 0, 3, 1], [39, 2, 27, 1, 5, 1, 1, 1],
    [4, 2, 3, 1, 0, 0, 0, 2], [4, 2, 3, 1, 1, 0, 2, 0], [4, 2, 3, 1, 0, 0, 4, 2, []],
    ...[2, 4, 5, 9].map(w => [2 * w, 2, w, 1, 0, 0, 2 * w, 2]),
    ...[4, 8, 12, 17].map(h => [3, h + 1, 2, h, 1, 0, 1, h + 1]),
    ...[64, 65, 128].map(h => [1, h, 1, 1, 0, 0, 1, h]),
    [1, 129, 1, 2, 0, 64, 1, 1], // Both new rows overlap row 64, though neither samples it.
    [49, 1, 3, 1, 0, 0, 49, 1, [[0, 0], [32, 0]]], // Both reach the same new group.
    [19, 8, 10, 1, 3, 0, 16, 8, [[18, 7]]], // One mark in the last row, with two words in each.
    ...[[128, 1], [129, 1], [129, 2], [129, 4], [129, 5], [257, 10]].map(([w, h]) =>
        [w, h, Math.ceil(w / 2), 1, 0, 0, w, h, [[0, 0], [w - 1, h - 1]]]),
],
    function* shrink_areas(execute, w, h, newW, newH, x, y, columns, rows, marked) {
        const words = Math.ceil(w / 16), newWords = Math.ceil(newW / 16);
        const hasMark = (j, k) => marked ? marked.some(([u, v]) => j === u && k === v) : x <= j && j < x + columns && y <= k && k < y + rows;
        const prepare = m => {
            m.pixels = opaquePixels(m, w * h, 16);
            m.old = samples(m, "old", OUT, newW * newH, 32);
            m.scratch(LAST, 0x4010);
            const bits = k => many(words, word => range(0, 16).filter(i => hasMark(16 * word + i, k)).reduce((sum, i) => sum + 2 ** i, 0));
            m.write(MORE, [x, y, columns, rows], 32);
            m.write(ABOVE, range(0, h).flatMap(bits), 16);
            return [IN, OUT, w, h, newW, newH, MORE, ABOVE, MORE + 16, 0, 0];
        };
        // A mark counts anywhere in the area. Only the colors can be sampled at 64 midpoints instead.
        const across = many(newW, i => sharesOf(i, w, newW)), down = many(newH, k => rowsOfArea(k, h, newH));
        const above = many(newH, k => sharesOf(k, h, newH)).map(rows => across.map(columns => columns.some(([u]) => rows.some(([v]) => hasMark(u, v)))));
        const isChanged = (i, k) => above[k].slice(i & ~3, (i & ~3) + 4).includes(true);
        for (const m of execute(prepare)) {
            yield [m.returned, 1];
            const now = m.read(OUT, newW * newH, 32);
            for (const [k, i] of pairs(range(0, newH), range(0, newW))) {
                const out = m.read(OUT + 4 * (k * newW + i), 4);
                if (!isChanged(i, k)) {
                    yield [pixelOf(out), m.old[k * newW + i]];
                    continue;
                }
                for (let c = 0; c < 3; c++) {
                    if (w === 2 * newW && h === 2 * newH) {
                        // Four opaque pixels. Check the half-unit bound directly on integers, as in halves().
                        const four = pairs(across[i], down[k]).map(([[u], [v]]) => whole(m.pixels[4 * (v * w + u) + c]));
                        yield within(whole(out[c]).mul(4).sub(Sum(four)), -2, 2);
                    } else yield new Near(out[c], meanOfArea(m.pixels, w, c, across[i], down[k]), CLOSE);
                }
                yield [out[3], 255];
            }
            const changed = m.read(MORE + 16, newH * newWords, 16);
            for (let k = 0; k < newH; k++) yield* zip(changed.slice(k * newWords), wordsOfMarks(many(newW, i => isChanged(i, k) ? [now[k * newW + i], m.old[k * newW + i]] : same())));
        }
    });

/* ---- Resizer for planes: planes.c ---- */

const COLOR_ONE = 14392, FROM_LUMA_ONE = 19077, FROM_COLOR_ONE = 18651;
const PLANE_PAIRS = 13;

/** A table for two new samples at a time, for each of these windows of source samples. Both have any weights of a Lanczos
    kernel. Each window has them in another order. Returns the products for each new sample: weights and places in the source. */
function weightsForTwo(m, at, each, starts) {
    const count = 2 * each, weights = many(2 * count, i => m.unknown(`w${i}`, 16)), both = [0, count];
    m.weights = weights.map(signed);
    m.choose = () => namedValues("w", both.flatMap(() => someWeights(count, random.between(LANCZOS_ONE, 2 * LANCZOS_ONE)).map(x => random.one([1, 1, -1]) * x)));
    m.assumed = both.map(one => Sum(m.weights.slice(one, one + count).map(magnitude)).le(2 * LANCZOS_ONE));
    return starts.flatMap((start, i) => {
        const order = many(count, k => (i + k) % count);
        for (let pair = 0; pair < each; pair++) {
            m.write(at + 8 * (i * each + pair), both.flatMap(one => [0, 1].map(k => weights[one + order[2 * pair + k]])), 16);
        }
        return both.map(one => order.map((k, j) => [m.weights[one + k], start + j]));
    });
}
// Of the five ranges, FROM_BRIGHTNESS has the largest sum. Even there, the absolute weights
// in these cases fit the bound in weightsForTwo.
if (1.6 * FROM_LUMA_ONE + PLANE_PAIRS > 2 * LANCZOS_ONE) throw new Error("the absolute weights can exceed the bound for a plane");
RELIES.push(["weightsForTwo", ...relies("test/weights.c", "if (all > 1.6 * one + pairs)")]);

/** Where the sums for column x of these four new rows are: a vector has two columns */
const placeInSums = (x, row) => 8 * Math.floor(x / 2) + 2 * row + x % 2;

// Sums of rows with any weights, for two new rows. They have six more bits than samples.
proof("PLANES", [[1], [2], [3], [4]], function* planes_down(execute, each) {
    for (const n of each === 1 ? [0, 16, 32, 5] : [16]) {
        const all = Math.ceil(n / 16) * 16, stride = all + 8;
        const prepare = m => {
            m.table = weightsForTwo(m, ABOVE, each, [0]);
            m.rows = many(2 * each, j => samples(m, `row${j}_`, IN + j * stride, n, 8, { margin: upTo(n, 16) }));
            for (let x = n; x < all; x++) for (const row of [0, 1]) m.scratch(OUT + 2 * placeInSums(x, row), 2);
            return [IN, stride, ABOVE, each, OUT, n];
        };
        for (const m of execute(prepare)) {
            for (let x = 0; x < n; x++) {
                for (const [row, products] of m.table.entries()) {
                    const [result] = m.read(OUT + 2 * placeInSums(x, row), 1, 16);
                    const total = new Weighted(products.map(([weight, at]) => [weight, whole(m.rows[at][x])]), 2 * LANCZOS_ONE);
                    yield new Near(result, new Real([[Fraction.of(1, 256), total]]), 0.5, { low: -32768, high: 32767 });
                }
            }
        }
    }
});

// Sums for four rows, which can become columns. In either direction the weights change the range.
// Black is 0 in JPEG and 16 in WebP. Neutral colors stay at 128. The usual numbers of pairs have
// functions of their own, including 4 and 7 for the short kernel.
proof("PLANES", pairs(range(1, PLANE_PAIRS + 1), pairs(range(0, 5), [0, 1])).map(x => x.flat()),
    relies("planes.h", "JPEG_RANGE, WEBP_BRIGHTNESS, WEBP_COLORS, FROM_BRIGHTNESS, FROM_COLORS"),
    relies("planes.c", "LUMA_ONE = 14071, COLOR_ONE = 14392, FROM_LUMA_ONE = 19077, FROM_COLOR_ONE = 18651"),
    function* planes_across(execute, each, kind, turn) {
        const offset = (from, to, one) => Fraction.of(to).sub(Fraction.of(from * one, LANCZOS_ONE));
        const [middle, low, high] = [
            [0, 0, 255], [16, 16, 235], [offset(128, 128, COLOR_ONE), 0, 255],
            [offset(16, 0, FROM_LUMA_ONE), 0, 255], [offset(128, 128, FROM_COLOR_ONE), 0, 255],
        ][kind];
        for (const n of [0, each < 4 ? 13 : 16]) {
            const all = Math.ceil(n / 8) * 8, stride = turn ? 7 : 19, place = (x, row) => OUT + (turn ? x * stride + row : row * stride + x);
            const prepare = m => {
                const starts = many(all / 2, i => 2 * (3 * i % 5));
                m.samples = samples(m, "x", IN, n ? 4 * (2 * each + 8) : 0, 16);
                m.write(MORE, starts.flatMap(start => [start, start + 2 * each]), 32);
                m.table = weightsForTwo(m, ABOVE, each, starts);
                for (let x = n; x < all; x++) for (let row = 0; row < 4; row++) m.scratch(place(x, row), 1);
                return [IN, MORE, ABOVE, each, OUT, n, kind, turn, stride];
            };
            for (const m of execute(prepare)) {
                for (let x = 0; x < n; x++) {
                    for (let row = 0; row < 4; row++) {
                        const products = m.table[x].map(([weight, at]) => [weight, signed(m.samples[placeInSums(at, row)])]);
                        const exact = new Real([[Fraction.of(1, 1 << 20), new Weighted(products, 2 * LANCZOS_ONE)]], middle);
                        yield new Near(m.read(place(x, row), 1)[0], exact, 0.5, { low, high });
                    }
                }
            }
        }
    });

// Eight rows become columns.
proof("PLANES", [[]], function* planes_turn(execute) {
    for (const n of [8, 24]) {
        const stride = 11;
        const prepare = m => {
            m.lines = samples(m, "x", IN, 8 * n);
            return [IN, OUT, stride, n];
        };
        for (const m of execute(prepare)) for (let x = 0; x < n; x++) yield* zip(m.read(OUT + x * stride, 8), every(m.lines, x, n));
    }
});

/* ---- Finding matches: RFC 1951 ---- */

// A match has a length and a distance: so many bytes are the same as those before by the distance, also if they overlap.
// Longer ones than that would give other bytes. The first n are known already. The window has some more bytes in front of both places.
const EARLIER = 7;
proof("DEFLATE", [[1, 3, 40], [7, 16, 17], [20, 0, 33], [40, 16, 16], [3, 5, 5], [18, 16, 60]], function* deflate_same(execute, distance, n, most) {
    const prepare = m => {
        // The code compares 16 bytes at a time. Those behind the most can be anything.
        m.window = samples(m, "x", IN + EARLIER, distance + most + 16);
        return [IN, EARLIER + distance, distance, n, most];
    };
    for (const m of execute(prepare)) yield [m.returned, range(n, most).reduceRight((length, k) => If(m.window[distance + k].ne(m.window[k]), word(k), length), word(most))];
});

// How many bytes in front of both places are the same, too, up to seven
proof("DEFLATE", [[1], [5], [8], [30]], function* deflate_before(execute, distance) {
    const prepare = m => {
        m.bytes = samples(m, "x", IN, distance + 8);
        return [IN + distance + 8, distance];
    };
    for (const m of execute(prepare)) {
        const before = many(8, i => m.bytes[distance + 7 - i].ne(m.bytes[7 - i])); // the nearest one first
        yield [m.returned, before.slice(0, 7).reduceRight((count, differs, i) => If(differs, word(i), count), word(7))];
    }
});

// A match only replaces the best one if it saves more, and then it has all of its equal bytes, at least three. If fewer than 16
// are the same, these can be more than `most`: the caller only looks for matches where so many bytes follow.
proof("DEFLATE", [[1, 40], [9, 20], [33, 16]], relies("deflate.c", "if (length < SHORTEST)"), function* deflate_better(execute, distance, most) {
    const prepare = m => {
        m.window = samples(m, "x", IN + EARLIER, distance + Math.max(most, 16) + 16);
        m.best = samples(m, "best", OUT, 3, 32);
        m.gains = samples(m, "gain", ABOVE, 16);
        m.costs = samples(m, "cost", MORE, 16);
        return [OUT, IN, EARLIER + distance, distance, most, ABOVE, MORE];
    };
    for (const m of execute(prepare)) {
        const same = many(Math.max(most, 16), k => m.window[distance + k].eq(m.window[k]));
        const lengthOf = most => range(0, most).reduceRight((length, k) => If(same[k], length, word(k)), word(most));
        const real = If(lengthOf(16).lt(16), lengthOf(16), lengthOf(Math.max(most, 16)));
        // How many bits it saves only decides between matches which are all right.
        const cost = whole(m.costs[31 - Math.clz32(distance - 1 | 1)]);
        const bits = many(5, i => real.ge(32 << i)).reduceRight((all, isLarger, i) => If(isLarger, word(i + 1), all), word(0));
        const gain = whole(chosen(If(real.lt(16), real, 16).sub(1), m.gains)).sub(cost).add(If(real.lt(16), word(0), real.sub(16).shr(1).sub(bits.mul(2))));
        const isBetter = And(real.ge(3), gain.gt(m.best[2]));
        yield* zip(m.read(OUT, 3, 32), [real, word(distance), gain].map((x, i) => If(isBetter, x, m.best[i])));
    }
});

proof("DEFLATE", [[0], [1], [16], [33], [80], [128]], function* deflate_literals(execute, n) {
    const more = upTo(n, 16);
    const prepare = m => {
        m.bytes = samples(m, "x", IN, n, 8, { margin: more });
        m.scratch(OUT + n, more);
        return [OUT, IN, n];
    };
    for (const m of execute(prepare)) yield* zip(m.read(OUT, n), m.bytes);
});

/* ---- SVG: https://www.w3.org/TR/filter-effects-1/, https://www.w3.org/TR/compositing-1/ ---- */

// Pixels have alpha multiplied into their colors, so no part is larger than alpha.

/** The nearest number to x / 255, for terms with 16 bits. There are no halves, because 255 is odd. The loop below shows that
 * this is the same for all numbers which can come here. */
const over255 = x => low8(LShR(x.add(128).add(LShR(x.add(128), 8)), 8));
for (let x = 0; x <= 255 * 255; x++) {
    if ((x + 128 + (x + 128 >> 8)) >> 8 !== Math.round(x / 255)) throw new Error(`${x} / 255 is another number`);
}

const half = x => ZeroExt(8, x), rest = x => x.not(); // 255 - x for a byte
/** A part of a pixel that is only covered by some of 255 */
const fade = (part, alpha) => over255(half(part).mul(half(alpha)));
/** A pixel on top of another one: the parts of both, with the lower one covered by the other */
const over = (under, top) => under.map((part, i) => top[i].add(fade(part, rest(top.at(-1)))));

// Nothing is brighter than what covers it, and less stays less.
const faded = (part, alpha) => Math.round(part * alpha / 255);
for (const [part, alpha] of pairs(range(0, 256), range(0, 256))) {
    if (faded(part, alpha) > alpha || part && faded(part - 1, alpha) > faded(part, alpha)) throw new Error("fade() isn't what the proofs need");
}

const pixelsOf = bytes => range(0, bytes.length, 4).map(i => bytes.slice(i, i + 4));
const premultiplied = bytes => pixelsOf(bytes).flatMap(p => p.slice(0, 3).map(part => ULE(part, p[3])));

// Section 9.1 of Compositing: what counts of the upper pixel and of the lower one, for their alphas
const JOINED = [[() => 255, a => 255 - a], [(_, b) => b, () => 0], [(_, b) => 255 - b, () => 0], [(_, b) => b, a => 255 - a], [(_, b) => 255 - b, a => 255 - a]];
const LIGHTER = JOINED.length;
// The sum of both is at most 255 * 255. It's largest if all parts are as large as alpha.
for (const [upper, lower] of JOINED) {
    for (const [a, b] of pairs(range(0, 256), range(0, 256))) if (a * upper(a, b) + b * lower(a, b) > 255 * 255) throw new Error("the sum doesn't fit");
}

proof("SVG_EFFECTS", pairs(range(0, LIGHTER + 1), [1, 4, 11]), function* svg_joined(execute, how, n) {
    const prepare = m => {
        m.top = samples(m, "top", OUT, 4 * n);
        m.under = samples(m, "under", IN, 4 * n);
        return [OUT, IN, n, how];
    };
    const number = x => isTerm(x) ? half(x) : BitVecVal(x, 16), inverse = f => (a, b) => {
        // f() is one of four: 0, 255, an alpha or 255 minus one.
        const [low, high] = [f(1, 3), f(2, 5)];
        return low === high ? low : low === 1 ? a : low === 3 ? b : low === 254 ? rest(a) : rest(b);
    };
    for (const m of execute(prepare)) {
        const tops = pixelsOf(m.top), unders = pixelsOf(m.under);
        for (const [i, out] of pixelsOf(m.read(OUT, 4 * n)).entries()) {
            const [a, b] = [tops[i], unders[i]];
            for (let c = 0; c < 4; c++) {
                if (how === LIGHTER) yield [whole(out[c]), limited(whole(a[c]).add(whole(b[c])), 0, 255)];
                else {
                    const [upper, lower] = JOINED[how].map(f => number(inverse(f)(a[3], b[3])));
                    yield [out[c], over255(half(a[c]).mul(upper).add(half(b[c]).mul(lower)))];
                }
            }
        }
    }
});

// feMorphology: the largest or the smallest parts of two pixels. The result is in the place of the first one, which no later
// pixel looks at.
proof("SVG_EFFECTS", pairs([1, 2, 3, 4, 9], [1, 3, 4, 6, 12, 18]).flatMap(x => [[...x, 0], [...x, 1]]), function* svg_spread(execute, step, n, largest) {
    const prepare = m => {
        m.old = samples(m, "p", IN, 4 * (n + step), 8, { margin: 0 });
        return [IN, step, n, largest];
    };
    for (const m of execute(prepare)) {
        const out = m.read(IN, 4 * (n + step));
        for (const [i, x] of m.old.entries()) {
            const y = m.old[i + 4 * step];
            yield [out[i], i < 4 * n ? If(largest ? UGT(x, y) : ULT(x, y), x, y) : x];
        }
    }
});

// A blur has steps in two directions. The first one leaves sums in units of 1/32, and the other one rounds them to a level. The
// weights for halving are 1, 3, 3 and 1, and those for doubling 3 and 1. Only the weights of a last small blur need rounding
// before that: 1/64 for each product, of which there are up to 7. So a step in both directions is at most this far from the
// exact mean:
//
//   0.5           at the end
//   0.110         7 products of the first direction, which count as much as the weights of the other one, that is 1 together
//   0.110         7 products of the other one
//
// That's less than 1 level. native/proofs/Spec doesn't have blurs. The specification allows other weights than those of a normal
// distribution, whose differences to them are larger.
const KEEP = 0, HALVE = 1, DOUBLE = 2, SUM = 3, MOST_SUM = 255 * 32;
/** The weights for a radius, like those that the code finds: all of them in both directions are 32768. */
const BLURS = { 1: [19660, 6554], 3: [13108, 7208, 2294, 328], 6: [6534, 5768, 3964, 2122, 884, 288, 91] };
for (const [first, ...others] of Object.values(BLURS)) if (first + 2 * others.reduce((a, b) => a + b) !== 32768) throw new Error("these aren't weights");

const blurWeights = radius => many(7, i => BitVecVal((BLURS[radius] ?? [])[i] ?? 0, 16));
const BLUR_ROOM = 4; // read_canvas() always reads four more pixels, see hold_row().

proof("SVG_EFFECTS", [...pairs([KEEP, HALVE, DOUBLE], [4, 8]).map(([how, n]) => [n, how, 0]), [4, SUM, 1], [4, SUM, 3], [4, SUM, 6]],
relies("svg/effects.c", "read_canvas(from, columns.from, row, columns.to - columns.from + 4, line);"), function* svg_across(execute, n, how, radius) {
    const count = { [KEEP]: n, [HALVE]: 2 * n + 2, [DOUBLE]: n / 2 + 2, [SUM]: n + 2 * radius }[how];
    const prepare = m => {
        m.pixels = samples(m, "p", IN, 4 * count, 8, { margin: 4 * BLUR_ROOM });
        m.write(ABOVE, blurWeights(radius), 16);
        return [IN, n, how, radius, ABOVE, OUT];
    };
    for (const m of execute(prepare)) {
        const sums = m.read(OUT, 4 * n, 16);
        for (let i = 0; i < 4 * n; i++) {
            const x = i >> 2, c = i % 4, at = k => whole(m.pixels[4 * k + c]);
            if (how === KEEP) yield [whole(sums[i]), at(x).mul(32)];
            else if (how === HALVE) yield [whole(sums[i]), Sum([1, 3, 3, 1].map((weight, k) => at(2 * x + k).mul(weight))).mul(4)];
            // An even pixel is closer to the one before, whose place is x / 2, and an odd one to the next one.
            else if (how === DOUBLE) yield [whole(sums[i]), at((x >> 1) + 1).mul(3).add(at(x % 2 ? (x >> 1) + 2 : x >> 1)).mul(8)];
            else {
                const weights = range(-radius, radius + 1).map(k => [Fraction.of(BLURS[radius][Math.abs(k)], 1024), at(x + radius + k)]);
                yield new Near(sums[i], new Real(weights), (radius + 1) / 2, { high: 32767 });
            }
        }
    }
});

proof("SVG_EFFECTS", [[8, KEEP, 0], [8, HALVE, 0], [8, DOUBLE, 0], [4, SUM, 1], [4, SUM, 3], [8, SUM, 6]], function* svg_down(execute, n, how, radius) {
    const rows = { [KEEP]: 1, [HALVE]: 4, [DOUBLE]: 2, [SUM]: 2 * radius + 1 }[how], size = 8 * n;
    // Rows take turns at their places.
    const starts = many(13, i => i < rows ? size * ((i + 1) % rows) : 0);
    const prepare = m => {
        m.sums = samples(m, "s", IN, 4 * n * rows, 16);
        m.assumptions = m.sums.map(x => new Limit(x, MOST_SUM));
        m.assumed = m.sums.map(x => ULE(x, MOST_SUM));
        m.choose = () => Object.fromEntries(m.sums.map(x => [x.name, random.one([0, MOST_SUM, random.between(0, MOST_SUM)])]));
        m.write(MORE, starts.map(word), 32);
        m.write(ABOVE, blurWeights(radius), 16);
        return [IN, n, MORE, how, radius, ABOVE, OUT];
    };
    for (const m of execute(prepare)) {
        const weights = { [KEEP]: [32], [HALVE]: [4, 12, 12, 4], [DOUBLE]: [8, 24], [SUM]: range(-radius, radius + 1).map(k => BLURS[radius]?.[Math.abs(k)]) }[how];
        const all = how === SUM ? 32768 * 32 : how === KEEP ? 1024 : 1024;
        for (const [i, out] of m.read(OUT, 4 * n).entries()) {
            const mean = weights.map((weight, k) => [Fraction.of(weight, all), whole(m.sums[starts[k] / 2 + i])]);
            yield new Near(out, new Real(mean), 0.5 + (how === SUM ? (radius + 1) / 64 : 0));
        }
    }
});

/** How much of a pixel is covered, as one of 255, for the sum of its cells. Eight steps are enough. With even-odd, each complete
 * turn of the outline changes whether something is inside. */
const covered = (sum, evenOdd) => low8(coveredEighths(coveredSteps(sum, evenOdd)));
function coveredSteps(sum, evenOdd) {
    const FULL = 1 << 17, size = LANES.abs(sum), area = evenOdd ? LANES.min_u(partOfTurns(size), word(2 * FULL).sub(partOfTurns(size))) : size;
    return LShR(LANES.min_u(area, word(FULL)).add(FULL / 16), 14);
}
/** What is left of the area after all complete pairs of turns, which are its lowest 18 bits */
const partOfTurns = area => Concat(byte(0), Extract(23, 16, area).and(3), Extract(15, 0, area));
/** The nearest number to so many eighths of 255 */
const coveredEighths = steps => LShR(steps.mul(255).add(4), 3);
for (let i = 0; i <= 8; i++) if ((i * 255 + 4) >> 3 !== Math.round(i * 255 / 8)) throw new Error(`${i} / 8 of 255 is another number`);

// SVG 2, section 13: a row of a shape with a color, or with those of other pixels. The cells have what the outline adds from each
// pixel on. Long rows skip 16 pixels at a time if nothing changes there. Only some of their cells can be something else than zero.
// Short rows of one color have a loop for single pixels. With two of them, it goes on in all ways from anything before. Each proof is
// about rows whose cells differ from zero at some places and nowhere else, and together they have all places. Longer rows of one color
// can also change in the last whole four pixels, and behind them.
const placesIn = n => range(0, 2 ** n).map(bits => range(0, n).filter(i => bits >> i & 1));
proof("SVG_PAINT", [...[[1, 0], [4, 1], [6, 0], [3, 1], [8, 0]].map(x => [...x, 1]), ...pairs([0, 1], placesIn(2)).map(([evenOdd, open]) => [2, evenOdd, 0, open]),
    [0, 0, 0], [23, 1, 0, [17, 21]], ...pairs([0], [0, 1]).map(x => [53, ...x, [0, 21]])], relies("svg/cover.h", "FULL = 2 * PLACES * PLACES,"), relies("svg/paint.c", "enum { LEVELS = 8 };"),
function* svg_row(execute, n, evenOdd, picture, open = range(0, n)) {
    const isSingle = !picture && n < 16;
    const prepare = m => {
        m.old = samples(m, "old", OUT, 4 * n);
        m.color = m.unknown("color", 32);
        m.assumed = premultiplied(parts(m.color)); // If its alpha becomes 0, nothing is left.
        m.from = picture ? samples(m, "from", IN, 4 * n) : null;
        m.cells = many(n, i => open.includes(i) ? m.unknown(`cell${i}`, 32) : word(0));
        m.write(ABOVE, m.cells, 32);
        m.sums = m.cells.map((_, x) => m.cells.slice(0, x + 1).filter(cell => cell.isVariable).reduce((a, b) => a.add(b), word(0)));
        // The loop for single pixels adds all four parts at once, so none may be larger than 255. This follows from what the loop above
        // shows, like for svg_over().
        if (isSingle) for (const [x, p] of pixelsOf(m.old).entries()) {
            const top = parts(m.color).map(part => fade(part, covered(m.sums[x], evenOdd)));
            m.assumed.push(...top.slice(0, 3).map(part => ULE(part, top[3])), ...p.map(part => ULE(fade(part, rest(top[3])), rest(top[3]))));
        }
        if (isSingle) m.assumed.push(...m.cells.filter(cell => cell.isVariable).map(cell => cell.ne(0)));
        // Often, nothing changes in four pixels.
        m.choose = () => {
            const alpha = random.one([0, 255, random.some(256)]), color = many(4, i => BigInt(i < 3 ? random.some(alpha + 1) : alpha) << BigInt(8 * i));
            const values = { color: color.reduce((a, b) => a + b) }, before = random.one([0, 1 << 17, 5000, -(1 << 17)]);
            for (const [i, cell] of m.cells.entries()) if (cell.isVariable && !isSingle && random.often(75)) values[cell.name] = i ? 0 : BigInt.asUintN(32, BigInt(before));
            return values;
        };
        return [OUT, picture ? IN : 0, m.color, ABOVE, n, evenOdd];
    };
    for (const m of execute(prepare)) {
        const out = pixelsOf(m.read(OUT, 4 * n)), old = pixelsOf(m.old), from = picture ? pixelsOf(m.from) : Array(n).fill(parts(m.color));
        for (let x = 0; x < n; x++) {
            const alpha = covered(m.sums[x], evenOdd), top = from[x].map(part => fade(part, alpha)), results = zip(out[x], over(old[x], top));
            // Two parts of a color are multiplied at once there, and the solver has to see that each one is the same as alone. Nothing is
            // covered in front of the first cell.
            const cuts = [[{ term: coveredSteps(m.sums[x], evenOdd), low: 0, high: 8, few: true }], top.map(term => ({ term, low: 0, high: 255 }))];
            yield* isSingle && m.cells.slice(0, x + 1).some(cell => cell.isVariable) ? results.map(result => [...result, cuts]) : results;
        }
        yield* m.read(ABOVE, n, 32).map(cell => [cell, word(0)]);
    }
});

// Compositing and Blending Level 1, section 10.1. Each operation here
// rounds once to binary32, in the order used for premultiplied SVG rows.
// https://www.w3.org/TR/compositing-1/#blendingseparable
function svgPart(mode, back, source) {
    const { add, sub, mul, div, sqrt, abs } = FLOATS, zero = FPVal(0), one = FPVal(1);
    // Doubling a finite component by addition is exact, even for subnormals.
    const twice = x => add(x, x), shifted = x => add(twice(x), FPVal(-1));
    const lesser = (a, b) => If(fpLT(a, b), a, b), screen = (a, b) => sub(add(a, b), mul(a, b));
    const hard = (a, b, dark) => If(fpLEQ(b, FPVal(0.5)), dark, screen(a, shifted(b)));
    switch (mode) {
        case 0: return source;
        case 1: return mul(back, source);
        case 2: return screen(back, source);
        case 3: return hard(source, back, mul(back, twice(source)));
        case 4: return lesser(back, source);
        case 5: return If(fpGT(back, source), back, source);
        case 6: return If(fpEQ(back, zero), zero, If(fpGEQ(source, one), one, lesser(one, div(back, sub(one, source)))));
        case 7: return If(fpGEQ(back, one), one, If(fpLEQ(source, zero), zero, sub(one, lesser(one, div(sub(one, back), source)))));
        case 8: return hard(back, source, mul(twice(back), source));
        case 9: {
            const curve = If(fpLEQ(back, FPVal(0.25)), mul(back, add(mul(back, add(mul(back, FPVal(16)), FPVal(-12))), FPVal(4))), sqrt(back));
            const dark = mul(sub(one, back), mul(back, sub(one, twice(source))));
            return If(fpLEQ(source, FPVal(0.5)), sub(back, dark), add(back, mul(shifted(source), sub(curve, back))));
        }
        case 10: return abs(sub(back, source));
        case 11: return sub(add(back, source), mul(twice(back), source));
        default: throw new Error("no component blend for " + mode);
    }
}

// 30 independent bits cover [0, 2), including subnormals, both ends
// of the unit interval, and every rounded ratio used by blend().
proof("SVG_PAINT", range(0, 12).map(x => [x]), function* svg_component(execute, mode) {
    const prepare = m => {
        m.base = lowFloat(m.unknown("base", 30));
        m.source = lowFloat(m.unknown("source", 30));
        const choices = [0, 1, 0x3e800000, 0x3ec00000, 0x3f000000, 0x3f400000, 0x3f800000];
        m.choose = () => ({ base: random.one(choices), source: random.one(choices) });
        return [mode, m.base, m.source];
    };
    for (const m of execute(prepare)) {
        const result = svgPart(mode, fpBVToFP(m.base), fpBVToFP(m.source));
        yield [m.returned, fpToIEEEBV(result)];
    }
});

proof("SVG_PAINT", [...pairs([1, 4, 7], [255, 254, 128, 1, 0]), [9, 255], [9, 254]], function* svg_over(execute, n, alpha) {
    const prepare = m => {
        m.old = samples(m, "old", OUT, 4 * n);
        m.from = samples(m, "from", IN, 4 * n);
        m.assumed = premultiplied(m.from);
        // So no part of the result is larger than 255. These two follow from what the loop above shows. The solver takes minutes
        // to find that out.
        m.top = pixelsOf(m.from).map((p, x) => p.map(part => x < n - n % 4 && alpha === 255 ? part : fade(part, byte(alpha))));
        for (const p of m.top) m.assumed.push(...p.slice(0, 3).map(part => ULE(part, p[3])));
        for (const [i, p] of pixelsOf(m.old).entries()) m.assumed.push(...p.map(part => ULE(fade(part, rest(m.top[i][3])), rest(m.top[i][3]))));
        m.choose = () => Object.fromEntries(range(0, n).flatMap(x => {
            const alpha = random.some(256);
            return many(4, i => [m.from[4 * x + i].name, i < 3 ? random.some(alpha + 1) : alpha]);
        }));
        return [OUT, IN, n, alpha];
    };
    for (const m of execute(prepare)) {
        for (const [i, out] of pixelsOf(m.read(OUT, 4 * n)).entries()) yield* zip(out, over(pixelsOf(m.old)[i], m.top[i]));
    }
});

proof("SVG_PAINT", [[1], [4], [7], [9]], function* svg_clipped(execute, n) {
    const prepare = m => {
        m.old = samples(m, "old", OUT, 4 * n);
        m.shape = samples(m, "shape", IN, 4 * n);
        return [OUT, IN, n];
    };
    for (const m of execute(prepare)) yield* zip(m.read(OUT, 4 * n), m.old.map((part, i) => fade(part, m.shape[i | 3])));
});

proof("SVG_PAINT", [[1], [4], [7], [9]], function* svg_multiplied(execute, n) {
    const prepare = m => {
        m.old = samples(m, "p", IN, 4 * n);
        return [IN, n];
    };
    for (const m of execute(prepare)) yield* zip(m.read(IN, 4 * n), m.old.map((part, i) => i % 4 === 3 ? part : fade(part, m.old[i | 3])));
});

// The other way: the nearest straight colors, for each alpha. Pixels without alpha have no color. The next 16 are all opaque or
// empty, and then there are less than 16.
proof("SVG_PAINT", range(0, 256, 32).map(first => [first]), function* svg_straight(execute, first) {
    const alphas = [...range(first, first + 32), ...many(18, i => i % 2 * 255), first + 1, first + 17, first + 30], n = alphas.length;
    const prepare = m => {
        m.old = samples(m, "p", IN, 4 * n).map((part, i) => i % 4 === 3 ? byte(alphas[i >> 2]) : part);
        m.write(IN, m.old);
        return [IN, n];
    };
    for (const m of execute(prepare)) {
        for (const [i, out] of m.read(IN, 4 * n).entries()) {
            const alpha = alphas[i >> 2];
            if (i % 4 === 3 || alpha === 0 || alpha === 255) yield [out, m.old[i]];
            // Only colors that are larger than alpha are further away than CLOSE. There are none.
            else yield new Near(out, new Real([[Fraction.of(255, alpha), whole(m.old[i])]]), alpha < 64 ? 0.504 : CLOSE);
        }
    }
});

// Cells in front of the result, or behind it, are zero. The next four aren't all zero, unless less are left.
proof("SVG_PAINT", pairs([[0, 3], [1, 14], [4, 16]], [0, 1]).map(x => x.flat()), function* svg_change(execute, from, to, last) {
    const prepare = m => {
        m.cells = samples(m, "c", IN, to, 32);
        m.choose = () => Object.fromEntries(range(from, random.between(from, to)).map(i => [m.cells[last ? to + from - 1 - i : i].name, 0]));
        return [IN, from, to, last];
    };
    for (const m of execute(prepare)) {
        const at = Number(m.returned.value), skipped = last ? m.cells.slice(at, to) : m.cells.slice(from, at), next = last ? m.cells.slice(Math.max(at - 4, from), at) : m.cells.slice(at, Math.min(at + 4, to));
        yield [m.returned, at];
        yield And(BoolVal(from <= at && at <= to), ...skipped.map(x => x.eq(0)));
        if (next.length === 4) yield Or(next.map(x => x.ne(0)));
    }
});

/* ---- TIFF 6.0 and its technical notes ---- */

// Section 3 and 4: samples with less than eight bits begin in the highest bits of a byte. The scale makes the largest one 255, or
// is 1 for numbers of a palette. The code writes whole vectors, and there is room behind each row.
const TIFF_SLACK = 64;
proof("SAMPLES_OF_TIFF", pairs([[1, 1], [1, 255], [2, 1], [2, 85], [4, 1], [4, 17]], [1, 16, 19, 40, 64]).map(x => x.flat()), function* tiff_unpacked(execute, bits, scale, n) {
    const prepare = m => {
        m.bytes = samples(m, "x", IN, Math.ceil(n * bits / 8), 8, { margin: 16 });
        m.scratch(OUT + n, upTo(n, 16));
        return [IN, OUT, n, bits, scale];
    };
    for (const m of execute(prepare)) {
        for (const [i, out] of m.read(OUT, n).entries()) {
            const low = 8 - bits - i * bits % 8;
            yield [out, ZeroExt(8 - bits, Extract(low + bits - 1, low, m.bytes[Math.floor(i * bits / 8)])).mul(scale)];
        }
    }
});

/** Section 14: a number is the difference to the one of the pixel before, modulo 2^8 or 2^16. */
const summed = (values, step) => {
    const sums = [];
    values.forEach((x, i) => sums.push(i < step ? x : sums[i - step].add(x)));
    return sums;
};
const wordsOf = (bytes, big) => range(0, bytes.length, 2).map(i => big ? Concat(bytes[i], bytes[i + 1]) : Concat(bytes[i + 1], bytes[i]));

proof("SAMPLES_OF_TIFF", [[1, 1], [1, 16], [1, 40], [1, 128], [3, 3], [3, 12], [3, 27], [3, 96], [4, 4], [4, 36], [4, 128], [2, 2], [2, 10], [2, 35], [5, 15], [5, 40], [6, 22], [18, 54], [18, 40], [16, 48], [6, 38], [17, 34]], function* tiff_summed(execute, step, n) {
    const prepare = m => {
        m.bytes = samples(m, "x", IN, n, 8, { margin: 16 });
        m.scratch(OUT + n, 16);
        return [IN, OUT, n, step];
    };
    for (const m of execute(prepare)) yield* zip(m.read(OUT, n), summed(m.bytes, step));
});

proof("SAMPLES_OF_TIFF", pairs([[1, 1], [1, 20], [1, 32], [3, 3], [3, 15], [3, 24], [4, 4], [4, 20], [4, 32], [2, 2], [2, 6], [2, 7], [5, 5]], [0, 1]).map(x => x.flat()), function* tiff_summed_words(execute, step, n, big) {
    const prepare = m => {
        m.bytes = samples(m, "x", IN, 2 * n, 8, { margin: 16 });
        m.scratch(OUT + 2 * n, 16);
        return [IN, OUT, n, step, big];
    };
    for (const m of execute(prepare)) yield* zip(m.read(OUT, n, 16), summed(wordsOf(m.bytes, big), step));
});

// 16 bits as the nearest one of 256 levels
proof("SAMPLES_OF_TIFF", pairs([1, 16, 20], [0, 1]), function* tiff_narrowed(execute, n, big) {
    const prepare = m => {
        m.bytes = samples(m, "x", IN, 2 * n, 8, { margin: 32 });
        m.scratch(OUT + n, upTo(n, 16));
        return [IN, OUT, n, big];
    };
    for (const m of execute(prepare)) yield* zip(m.read(OUT, n), range(0, 2 * n, 2).map(i => big ? nearestLevel(m.bytes[i], m.bytes[i + 1]) : nearestLevel(m.bytes[i + 1], m.bytes[i])));
});

// Technical note 3: the highest bytes of all numbers of a row come first, then the next ones, all of them as differences
proof("SAMPLES_OF_TIFF", [[1, 1], [16, 1], [18, 3], [5, 2], [4, 4], [18, 4], [3, 3], [5, 5], [16, 2], [12, 6], [20, 20], [6, 3], [9, 3], [8, 4], [25, 5], [21, 17], [36, 18], [16, 16], [11, 11], [27, 27]], function* tiff_joined(execute, n, step) {
    const prepare = m => {
        m.bytes = samples(m, "x", IN, 4 * n, 8, { margin: 16 });
        m.margin(OUT + 4 * n, 4 * n + TIFF_SLACK);
        m.scratch(OUT + 4 * n, 4 * n + TIFF_SLACK);
        return [IN, OUT, n, step];
    };
    for (const m of execute(prepare)) {
        const bytes = summed(m.bytes, step);
        yield* zip(m.read(OUT, n, 32), many(n, i => Concat(many(4, k => bytes[k * n + i]))));
    }
});

// Section 6 and 16, and the tag ExtraSamples: a row as blue, green, red and alpha
const TIFF_RGB = 0, TIFF_GRAY = 1, TIFF_FEW = 2, TIFF_CMYK = 3;
proof("PIXELS_OF_TIFF", [[TIFF_RGB, 3, 0, 0], [TIFF_RGB, 4, 0, 0], [TIFF_RGB, 4, 1, 0], [TIFF_RGB, 5, 0, 0], [TIFF_RGB, 5, 1, 0], [TIFF_GRAY, 1, 0, 0], [TIFF_GRAY, 1, 0, 1], [TIFF_GRAY, 2, 1, 0], [TIFF_GRAY, 2, 0, 1],
    [TIFF_FEW, 1, 0, 0], [TIFF_CMYK, 4, 0, 0]].flatMap(x => (x[0] === TIFF_GRAY || x[0] === TIFF_FEW ? [1, 18, 40, 64] : [1, 6, 10, 16]).map(n => [...x, n])),
function* tiff_row(execute, colors, step, alpha, inverted, n) {
    const prepare = m => {
        m.bytes = colors === TIFF_FEW ? many(n, i => ZeroExt(4, m.unknown(`i${i}`, 4))) : samples(m, "x", IN, step * n);
        if (colors === TIFF_FEW) m.write(IN, m.bytes);
        m.margin(IN + step * n, TIFF_SLACK);
        m.few = samples(m, "few", ABOVE, 48);
        m.scratch(OUT + 4 * n, TIFF_SLACK);
        return [IN, OUT, n, colors, step, alpha, inverted, ABOVE];
    };
    for (const m of execute(prepare)) {
        const out = pixelsOf(m.read(OUT, 4 * n));
        for (let i = 0; i < n; i++) {
            const s = m.bytes.slice(step * i, step * (i + 1)), opaque = byte(255);
            // Inks take light away: what one of them leaves is covered by the black one.
            const color = colors === TIFF_RGB ? [s[2], s[1], s[0]] : colors === TIFF_GRAY ? Array(3).fill(inverted ? rest(s[0]) : s[0])
                : colors === TIFF_FEW ? [0, 16, 32].map(at => chosen(s[0], m.few.slice(at, at + 16))) : [2, 1, 0].map(c => fade(rest(s[c]), rest(s[3])));
            yield* zip(out[i], [...color, alpha ? s[colors === TIFF_GRAY ? 1 : 3] : opaque]);
        }
    }
});

// Section 13: codes begin in the highest bits, and follow each other without gaps. Entries for strings begin behind 256 single bytes,
// twice as far away as their codes from 256 on: place c + min(c, 256).
proof("LZW_OF_TIFF", pairs(range(0, 8), range(9, 13)), relies("tiff-lzw.c", "CLEAR = 256"), function* tiff_codes(execute, bit, w) {
    const size = Math.ceil((bit + 8 * w) / 8);
    const prepare = m => {
        m.bytes = samples(m, "x", IN, size, 8, { margin: 16 - Math.min(size, 16) });
        return [IN, bit, w, OUT, ABOVE];
    };
    for (const m of execute(prepare)) {
        const stream = Concat(m.bytes), all = 8 * size, codes = many(8, i => ZeroExt(16 - w, Extract(all - 1 - bit - w * i, all - bit - w * (i + 1), stream)));
        yield* zip(m.read(OUT, 8, 16), codes.map(code => code.shl(2)));
        yield* zip(m.read(ABOVE, 8, 16), codes.map(code => code.add(If(ULT(code, 256), code, 256)).shl(2)));
    }
});

// Section 7, PlanarConfiguration: samples of three or four planes, one pixel after the other
proof("READER_OF_TIFF", pairs([3, 4], [1, 16, 18]), function* tiff_planes(execute, planes, n) {
    const starts = [IN, ABOVE, MORE, LAST];
    const prepare = m => {
        m.planes = many(planes, k => samples(m, `p${k}_`, starts[k], n, 8, { margin: upTo(n, 16) }));
        m.scratch(OUT + planes * n, TIFF_SLACK);
        return [OUT, ...starts.map((start, k) => k < planes ? start : 0), n];
    };
    for (const m of execute(prepare)) yield* zip(m.read(OUT, planes * n), many(n, i => m.planes.map(plane => plane[i])).flat());
});

/* ---- BMP: "Bitmap Storage" in the documentation of the Windows API ---- */

// Masks of red, green, blue and alpha. A field with n bits is a number of 2^n - 1, and the pixel has the nearest one of 255 for it.
const BITMAPS = { 16: [[0x7c00, 0x3e0, 0x1f, 0], [0xf800, 0x7e0, 0x1f, 0], [0xf00, 0xf0, 0xf, 0xf000]], 24: [[0xff0000, 0xff00, 0xff, 0]],
    32: [[0xff0000, 0xff00, 0xff, 0], [0xff0000, 0xff00, 0xff, 0xff000000], [0xff, 0xff00, 0xff0000, 0], [0xff00000, 0xff000, 0xff0, 0], [0x3ff00000, 0xffc00, 0x3ff, 0xc0000000]] };
proof("BMP", [...pairs([1, 4, 8], [1, 8, 11]).map(x => [...x, 0]), ...Object.entries(BITMAPS).flatMap(([depth, all]) => all.flatMap((_, i) => [1, 9, 12].map(w => [Number(depth), w, i])))],
function* bmp_row(execute, depth, w, number) {
    const size = Math.ceil(w * depth / 8), masks = BITMAPS[depth]?.[number];
    const prepare = m => {
        m.bytes = samples(m, "x", IN, size, 8, { margin: 0 });
        if (masks) m.write(ABOVE, masks.map(word), 32);
        else m.table = samples(m, "color", MORE, 2 ** depth, 32);
        return [IN, OUT, w, depth, ABOVE, MORE];
    };
    for (const m of execute(prepare)) {
        for (const [x, out] of m.read(OUT, w, 32).entries()) {
            if (!masks) {
                const low = 8 - depth - x * depth % 8;
                yield [out, chosen(ZeroExt(8 - depth, Extract(low + depth - 1, low, m.bytes[Math.floor(x * depth / 8)])), m.table)];
                continue;
            }
            const start = x * depth / 8, bytes = m.bytes.slice(start, start + depth / 8), value = whole(Concat(bytes.reverse()));
            const levels = [2, 1, 0, 3].map(k => {
                if (!masks[k]) return byte(255);
                const shift = Math.log2(masks[k] & -masks[k] >>> 0), most = masks[k] / 2 ** shift;
                return low8(UDiv(LShR(value, shift).and(most).mul(2 * 255).add(most), 2 * most));
            });
            yield* zip(parts(out), levels);
        }
    }
});
