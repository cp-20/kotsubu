// Check how symbolic.mjs treats each instruction, before prove.mjs relies on it.
//
//     instructions.mjs DIRECTORY
//
// This writes random programs with a few instructions each. symbolic.mjs executes them with unknown numbers, and simplifies
// what it finds. z3 has to prove that the results are those of the plain definitions here, which follow the specification:
// https://webassembly.github.io/spec/core/exec/numerics.html. replay.mjs repeats the programs with numbers in a real engine.
import { writeFileSync } from "node:fs";
import { answers } from "./pool.mjs";
import { Recorder, recorded, rehearse, variablesOf } from "./prove.mjs";
import * as random from "./random.mjs";
import { Module, run } from "./symbolic.mjs";
import {
    And, BitVec, BitVecVal, Concat, Extract, FPVal, If, LShR, Not, RNE, RTZ, RotateLeft, RotateRight, SRem, SignExt, Solver, Sum, UDiv, UGE, UGT, ULE, ULT, URem, ZeroExt,
    fpAbs, fpAdd, fpBVToFP, fpDiv, fpEQ, fpGEQ, fpGT, fpIsInf, fpIsNaN, fpIsNegative, fpLEQ, fpLT, fpMul, fpNeg, fpSignedToFP, fpSqrt, fpSub, fpToIEEEBV, fpToSBV, fpUnsignedToFP,
    isTerm, isTrue, simplify, substitute,
} from "./z3.mjs";

const IN = 0x100000, OUT = 0x130000;
const INPUTS = 80; // bytes
const SHAPES = { i8x16: 8, i16x8: 16, i32x4: 32, i64x2: 64 };
const SIZES = { i32: 32, i64: 64, v128: 128 };

const many = (count, f) => Array.from({ length: count }, (_, i) => f(i));

/* ---- Definitions ---- */

/** The lanes of a vector, or any parts of a number */
const split = (x, bits) => many(x.size / bits, i => Extract(bits * i + bits - 1, bits * i, x));
const joined = lanes => Concat(lanes.toReversed());
const wide = (x, bits, signed) => (signed ? SignExt : ZeroExt)(bits - x.size, x);

/** A number with a sign, saturated to fewer bits */
function limited(x, bits, signed) {
    const [low, high] = signed ? [-(1n << BigInt(bits - 1)), (1n << BigInt(bits - 1)) - 1n] : [0n, (1n << BigInt(bits)) - 1n];
    return Extract(bits - 1, 0, If(x.lt(low), low, If(x.gt(high), high, x)));
}

const number = (condition, bits = 32) => If(condition, BitVecVal(1, bits), BitVecVal(0, bits));
const ones = x => Sum(split(x, 1).map(bit => wide(bit, x.size, false)));
/** How many bits come before the first one that is set */
const zeros = bitsInOrder => bitsInOrder.reduceRight((result, bit, i) => If(bit.eq(1), i, result), BitVecVal(bitsInOrder.length, bitsInOrder.length));

const ORDER = {
    eq: (x, y) => x.eq(y), ne: (x, y) => x.ne(y), lt_s: (x, y) => x.lt(y), gt_s: (x, y) => x.gt(y), le_s: (x, y) => x.le(y), ge_s: (x, y) => x.ge(y),
    lt_u: ULT, gt_u: UGT, le_u: ULE, ge_u: UGE,
};
const SHIFTS = { shl: (x, y) => x.shl(y), shr_s: (x, y) => x.shr(y), shr_u: LShR };
const ONE = { neg: x => x.not().add(1), abs: x => If(x.lt(0), x.not().add(1), x) };
const add = (x, y) => x.add(y), sub = (x, y) => x.sub(y), mul = (x, y) => x.mul(y);

/** The exact result of f in more bits, back in as many as before */
const exactly = (f, signed) => (x, y) => limited(f(wide(x, 2 * x.size, signed), wide(y, 2 * x.size, signed)), x.size, signed);

const TWO = {
    add, sub, mul,
    min_s: (x, y) => If(x.lt(y), x, y), max_s: (x, y) => If(x.lt(y), y, x),
    min_u: (x, y) => If(ULT(x, y), x, y), max_u: (x, y) => If(ULT(x, y), y, x),
    add_sat_s: exactly(add, true), add_sat_u: exactly(add, false),
    sub_sat_s: exactly(sub, true), sub_sat_u: exactly(sub, false),
    avgr_u: (x, y) => Extract(x.size - 1, 0, LShR(wide(x, 32, false).add(wide(y, 32, false)).add(1), 1)),
    q15mulr_sat_s: (x, y) => limited(wide(x, 64, true).mul(wide(y, 64, true)).add(1 << 14).shr(15), 16, true),
    ...Object.fromEntries(Object.entries(ORDER).map(([name, f]) => [name, (x, y) => If(f(x, y), BitVecVal(-1, x.size), 0)])),
};
const exists = {
    i8x16: name => !["mul", "q15mulr_sat_s"].includes(name), i16x8: () => true, i32x4: name => !/sat|avgr/.test(name), i64x2: name => !/_u$|sat|min|max/.test(name),
};

// Each instruction: the kinds of what it takes and gives, how to choose numbers in the instruction itself, and its
// definition, which gets these first
const INSTRUCTIONS = new Map();

function define(name, takes, gives, f, choose = () => []) {
    INSTRUCTIONS.set(name, { takes, gives, choose, f });
}

const lane = count => () => [random.some(count)];
const zip = (f, lists) => lists[0].map((_, i) => f(...lists.map(list => list[i])));

const VECTORS = ["v128", "v128"], SIGNS = ["_s", "_u"];
for (const [shape, bits] of Object.entries(SHAPES)) {
    const count = 128 / bits, kind = bits === 64 ? "i64" : "i32", half = Object.keys(SHAPES).find(name => SHAPES[name] === bits / 2);
    const each = f => (_, ...v) => joined(zip(f, v.map(x => split(x, bits))));
    for (const [name, f] of Object.entries(ONE)) define(`${shape}.${name}`, ["v128"], "v128", each(f));
    for (const [name, f] of Object.entries(TWO)) if (exists[shape](name)) define(`${shape}.${name}`, VECTORS, "v128", each(f));
    for (const [name, f] of Object.entries(SHIFTS)) {
        define(`${shape}.${name}`, ["v128", "count"], "v128", (_, v, n) => joined(split(v, bits).map(x => f(x, BitVecVal(n % bits, bits)))));
    }
    define(`${shape}.splat`, [kind], "v128", (_, x) => joined(Array(count).fill(Extract(bits - 1, 0, x))));
    define(`${shape}.replace_lane`, ["v128", kind], "v128", ([n], v, x) => joined(split(v, bits).with(n, Extract(bits - 1, 0, x))), lane(count));
    for (const sign of bits < 32 ? SIGNS : [""]) {
        define(`${shape}.extract_lane${sign}`, ["v128"], kind, ([n], v) => wide(split(v, bits)[n], Math.max(bits, 32), sign === "_s"), lane(count));
    }
    define(`${shape}.all_true`, ["v128"], "i32", (_, v) => number(And(split(v, bits).map(x => x.ne(0)))));
    define(`${shape}.bitmask`, ["v128"], "i32", (_, v) => Sum(split(v, bits).map((x, i) => If(x.lt(0), BitVecVal(1 << i, 32), 0))));
    for (const sign of half ? SIGNS : []) {
        const halves = v => split(v, bits / 2).map(x => wide(x, bits, sign === "_s"));
        for (const [part, start] of [["low", 0], ["high", count]]) {
            define(`${shape}.extend_${part}_${half}${sign}`, ["v128"], "v128", (_, v) => joined(halves(v).slice(start, start + count)));
            define(`${shape}.extmul_${part}_${half}${sign}`, VECTORS, "v128", (_, a, b) => joined(zip(mul, [halves(a), halves(b)]).slice(start, start + count)));
        }
        if (bits === 64) continue;
        define(`${shape}.extadd_pairwise_${half}${sign}`, ["v128"], "v128", (_, v) => joined(many(count, i => halves(v)[2 * i].add(halves(v)[2 * i + 1]))));
        define(`${half}.narrow_${shape}${sign}`, VECTORS, "v128", (_, a, b) => joined([...split(a, bits), ...split(b, bits)].map(x => limited(x, bits / 2, sign === "_s"))));
    }
}

/** Sums of two neighbouring products. The lanes of b have a sign or not. */
const dot = (bits, signed) => (_, a, b) => {
    const products = zip(mul, [split(a, bits).map(x => wide(x, 2 * bits, true)), split(b, bits).map(x => wide(x, 2 * bits, signed))]);
    return joined(many(products.length / 2, i => products[2 * i].add(products[2 * i + 1])));
};
define("i32x4.dot_i16x8_s", VECTORS, "v128", dot(16, true));
define("i8x16.popcnt", ["v128"], "v128", (_, v) => joined(split(v, 8).map(ones)));
define("i8x16.swizzle", ["v128", "places"], "v128", (_, v, places) => joined(places.map(place => {
    if (isTerm(place)) return If(ULT(place, 16), Extract(7, 0, LShR(v, wide(place, 128, false).mul(8))), 0);
    return place < 16 ? split(v, 8)[place] : BitVecVal(0, 8);
})));
// For these, the programs have only operands whose results the specification fixes:
// https://webassembly.github.io/spec/core/exec/numerics.html#relaxed-operations. faults.mjs shows that symbolic.mjs knows
// nothing about the others.
for (const [name, second] of [["i8x16.swizzle", "relaxed places"], ["i16x8.q15mulr_sat_s", "not the lowest"]]) {
    define(name.replace(".", ".relaxed_").replace("_sat", ""), ["v128", second], "v128", INSTRUCTIONS.get(name).f);
}
for (const [shape, bits] of Object.entries(SHAPES)) {
    define(`${shape}.relaxed_laneselect`, [...VECTORS, `mask of ${shape}`], "v128", (_, ...v) => joined(zip((x, y, z) => If(z.eq(0), y, x), v.map(x => split(x, bits)))));
}
define("i16x8.relaxed_dot_i8x16_i7x16_s", ["v128", "seven bits"], "v128", dot(8, false));
define("i8x16.shuffle", VECTORS, "v128", (n, a, b) => joined(n.map(i => [...split(a, 8), ...split(b, 8)][i])), () => random.one([
    () => many(16, () => random.some(32)),
    () => {
        const start = random.some(17);
        return many(16, i => start + i);
    },
    () => many(4, () => random.some(8)).flatMap(i => many(4, k => 4 * i + k)),
])());
define("v128.and", VECTORS, "v128", (_, a, b) => a.and(b));
define("v128.or", VECTORS, "v128", (_, a, b) => a.or(b));
define("v128.xor", VECTORS, "v128", (_, a, b) => a.xor(b));
define("v128.andnot", VECTORS, "v128", (_, a, b) => a.and(b.not()));
define("v128.not", ["v128"], "v128", (_, a) => a.not());
define("v128.bitselect", [...VECTORS, "v128"], "v128", (_, a, b, c) => a.and(c).or(b.and(c.not())));
define("v128.any_true", ["v128"], "i32", (_, a) => number(a.ne(0)));

// Floats round to the nearest one, and z3 has the definitions of IEEE 754. The bits of a result that is not a number are
// those of ALIAS, if its sign is 0.
const ALIAS = 0x7fc00000;
const asBits = x => If(fpIsNaN(x), ALIAS, fpToIEEEBV(x));
/** The bits of a function of floats, from their bits */
const ofFloats = f => (...values) => asBits(f(...values.map(fpBVToFP)));
const eachFloat = f => (_, ...v) => joined(zip(f, v.map(x => split(x, 32))));
const FLOATS = ["floats", "floats"];
for (const [name, f] of Object.entries({ add: fpAdd, sub: fpSub, mul: fpMul, div: fpDiv })) {
    const exact = ofFloats((a, b) => f(RNE(), a, b));
    define(`f32x4.${name}`, FLOATS, "floats", eachFloat(exact));
    define(`f32.${name}`, ["f32", "f32"], "f32", (_, a, b) => exact(a, b));
}
for (const [name, f] of Object.entries({ pmin: (a, b) => If(fpLT(b, a), b, a), pmax: (a, b) => If(fpLT(a, b), b, a) })) define(`f32x4.${name}`, FLOATS, "floats", eachFloat(ofFloats(f)));
for (const [name, f] of Object.entries({ neg: fpNeg, abs: fpAbs, sqrt: x => fpSqrt(RNE(), x) })) define(`f32x4.${name}`, ["floats"], "floats", eachFloat(ofFloats(f)));
for (const [name, f] of Object.entries({ eq: fpEQ, ne: (a, b) => Not(fpEQ(a, b)), lt: fpLT, gt: fpGT, le: fpLEQ, ge: fpGEQ })) {
    const holds = (a, b) => f(fpBVToFP(a), fpBVToFP(b));
    define(`f32x4.${name}`, FLOATS, "v128", eachFloat((a, b) => If(holds(a, b), BitVecVal(-1, 32), 0)));
    define(`f32.${name}`, ["f32", "f32"], "i32", (_, a, b) => number(holds(a, b)));
}
for (const [sign, f] of [["_s", fpSignedToFP], ["_u", fpUnsignedToFP]]) {
    const exact = x => fpToIEEEBV(f(RNE(), x));
    define(`f32x4.convert_i32x4${sign}`, ["v128"], "floats", eachFloat(exact));
    define(`f32.convert_i32${sign}`, ["i32"], "f32", (_, x) => exact(x));
}
for (const sign of SIGNS) {
    // 160 bits are enough for all numbers.
    const exact = bits => {
        const x = fpBVToFP(bits), infinite = If(fpIsNegative(x), BitVecVal(-(1n << 158n), 160), 1n << 158n);
        return If(fpIsNaN(x), 0, limited(If(fpIsInf(x), infinite, fpToSBV(RTZ(), x, 160)), 32, sign === "_s"));
    };
    define(`i32x4.trunc_sat_f32x4${sign}`, ["floats"], "v128", eachFloat(exact));
    define(`i32.trunc_sat_f32${sign}`, ["f32"], "i32", (_, x) => exact(x));
}
define("i32x4.relaxed_trunc_f32x4_s", ["fitting floats"], "v128", INSTRUCTIONS.get("i32x4.trunc_sat_f32x4_s").f);
define("i32.reinterpret_f32", ["f32"], "i32", (_, x) => x);
define("f32.reinterpret_i32", ["i32"], "f32", (_, x) => x);
define("f32.abs", ["f32"], "f32", (_, x) => x.and(0x7fffffff));
define("f32.sqrt", ["f32"], "f32", (_, x) => asBits(fpSqrt(RNE(), fpBVToFP(x))));
define("f32x4.splat", ["f32"], "floats", (_, x) => joined([x, x, x, x]));
define("f32x4.extract_lane", ["floats"], "f32", ([n], v) => split(v, 32)[n], lane(4));
define("f32x4.replace_lane", ["floats", "f32"], "floats", ([n], v, x) => joined(split(v, 32).with(n, x)), lane(4));

for (const kind of ["i32", "i64"]) {
    const bits = SIZES[kind], plain = f => (_, ...values) => f(...values);
    for (const name of ["and", "or", "xor"]) define(`${kind}.${name}`, [kind, kind], kind, (_, a, b) => a[name](b));
    for (const [name, f] of Object.entries({ add, sub, mul, rotl: RotateLeft, rotr: RotateRight })) define(`${kind}.${name}`, [kind, kind], kind, plain(f));
    for (const [name, f] of Object.entries(SHIFTS)) define(`${kind}.${name}`, [kind, kind], kind, (_, a, b) => f(a, URem(b, bits)));
    for (const [name, f] of Object.entries(ORDER)) define(`${kind}.${name}`, [kind, kind], "i32", (_, a, b) => number(f(a, b)));
    // The quotient is rounded towards zero, and the rest belongs to that.
    for (const [name, f] of Object.entries({ div_s: (a, b) => a.div(b), div_u: UDiv, rem_s: SRem, rem_u: URem })) define(`${kind}.${name}`, [kind, "divisor"], kind, plain(f));
    define(`${kind}.eqz`, [kind], "i32", (_, a) => number(a.eq(0)));
    define(`${kind}.popcnt`, [kind], kind, plain(ones));
    define(`${kind}.ctz`, [kind], kind, (_, a) => zeros(split(a, 1)));
    define(`${kind}.clz`, [kind], kind, (_, a) => zeros(split(a, 1).reverse()));
    for (const size of [8, 16, 32]) if (size < bits) define(`${kind}.extend${size}_s`, [kind], kind, (_, a) => wide(Extract(size - 1, 0, a), bits, true));
}
define("i32.wrap_i64", ["i64"], "i32", (_, a) => Extract(31, 0, a));
define("i64.extend_i32_s", ["i32"], "i64", (_, a) => wide(a, 64, true));
define("i64.extend_i32_u", ["i32"], "i64", (_, a) => wide(a, 64, false));

const input = i => BitVec(`x${i}`, 8);

/** Numbers from the inputs, the first byte is the lowest one. Their place can be a term. */
function loaded(place, bits) {
    if (!isTerm(place)) return Concat(many(bits / 8, i => input(place + i)).reverse());
    const memory = Concat(many(INPUTS, input).reverse());
    return Extract(bits - 1, 0, LShR(memory, wide(place, memory.size, false).mul(8)));
}

const place = () => [random.some(INPUTS - 15)];
for (const [kind, bits] of Object.entries(SIZES)) {
    define(`${kind}.load`, [], kind, ([at]) => loaded(at, bits), place);
    for (const size of [8, 16, 32]) {
        if (size >= bits || bits === 128) continue;
        for (const sign of SIGNS) define(`${kind}.load${size}${sign}`, [], kind, ([at]) => wide(loaded(at, size), bits, sign === "_s"), place);
    }
}
for (const sign of SIGNS) {
    for (const size of [8, 16, 32]) define(`v128.load${size}x${64 / size}${sign}`, [], "v128", ([at]) => joined(split(loaded(at, 64), size).map(x => wide(x, 2 * size, sign === "_s"))), place);
}
for (const size of [8, 16, 32, 64]) {
    define(`v128.load${size}_splat`, [], "v128", ([at]) => joined(Array(128 / size).fill(loaded(at, size))), place);
    define(`v128.load${size}_lane`, ["v128"], "v128", ([at, n], v) => joined(split(v, size).with(n, loaded(at, size))), () => [...place(), random.some(128 / size)]);
}
for (const size of [32, 64]) define(`v128.load${size}_zero`, [], "v128", ([at]) => wide(loaded(at, size), 128, false), place);
// What these store. For them, the kind of the result is its number of bits.
define("f32.store", ["f32"], 32, (_, x) => x);
for (const [kind, bits] of Object.entries(SIZES)) {
    define(`${kind}.store`, [kind], bits, (_, x) => x);
    for (const size of [8, 16, 32]) if (size < bits && bits < 128) define(`${kind}.store${size}`, [kind], size, (_, x) => Extract(size - 1, 0, x));
}
for (const size of [8, 16, 32, 64]) define(`v128.store${size}_lane`, ["v128"], size, ([n], v) => split(v, size)[n], lane(128 / size));
// The proofs also use these, which need no definition: they are part of every program, or replay.mjs sees whether they do
// the right thing.
export const KNOWN = new Set([...INSTRUCTIONS.keys(), "i32.const", "i64.const", "f32.const", "v128.const", "f32.load"]);

/* ---- Programs ---- */

/** A constant as text and as a number. Many are special in some way. */
function constant(kind) {
    const bits = SIZES[kind], size = random.one([8, 16, 32, 64].filter(x => x <= bits)), top = 1n << BigInt(size - 1);
    const some = () => BigInt.asUintN(size, random.one([0n, 1n, -1n, top, top - 1n, 2n, 3n, 255n, 128n, random.bits(size)]));
    const same = random.often(70) ? some() : null, lanes = many(bits / size, () => same ?? some());
    const value = lanes.reduceRight((high, x) => high << BigInt(size) | x, 0n), inHex = x => `0x${x.toString(16)}`;
    const words = kind === "v128" ? `i32x4 ${many(4, i => inHex(value >> BigInt(32 * i) & 0xffffffffn)).join(" ")}` : inHex(value);
    return [`(${kind}.const ${words})`, BitVecVal(value, bits)];
}

/** A constant in each lane if it's a vector */
function floatConstant(kind, text) {
    const value = simplify(fpToIEEEBV(FPVal(Number(text))));
    text = `(f32.const ${text})`;
    return kind === "f32" ? [text, value] : [`(f32x4.splat ${text})`, joined([value, value, value, value])];
}

/** A constant, or a number from the inputs, in each lane if it's a vector */
function someFloat(kind) {
    const text = random.one(["0", "-0", "1", "0.5", "255", "12582912", "-1.5", "1e-40", "3.4e38", random.real(-9, 9).toFixed(4)]);
    if (random.often(50)) return floatConstant(kind, text);
    const [given, value] = apply("f32.convert_i32_s", 0);
    return kind === "f32" ? [given, value] : [`(f32x4.splat ${given})`, joined([value, value, value, value])];
}

/** A random expression as text, and what it is by definition */
function expression(kind, depth) {
    if (kind === "v128" && depth > 0 && random.often(5)) kind = "floats"; // Their bits are like all others.
    if (depth <= 0 || random.often(15)) return !SIZES[kind] ? someFloat(kind) : random.often(30) ? constant(kind) : apply(`${kind}.load`, 0);
    // Test all 32 bits at the root. Inside arithmetic only use floats
    // whose NaN payload, if any, is canonical, as in bitsOf().
    const names = [...INSTRUCTIONS.keys()].filter(name => INSTRUCTIONS.get(name).gives === kind && name !== "f32.reinterpret_i32");
    const chains = names.filter(name => /\.(add|mul)$/.test(name));
    if (!chains.length || !random.often(20)) return apply(random.one(names), depth);
    // A sum or product with three parts
    const name = random.one(chains);
    return apply(name, depth, apply(name, depth));
}

// What to do with random numbers so that a relaxed instruction can take them
const LIMITED = { "seven bits": ["and", 0x7f7f7f7f], "not the lowest": ["or", 0x00010001] };
const everyWord = x => `(v128.const i32x4 ${Array(4).fill(x).join(" ")})`;
const everyByte = places => `(v128.const i8x16 ${places.join(" ")})`;

/** A random operand of this kind for an instruction */
function operand(kind, name, depth) {
    if (kind === "count") {
        const n = random.one([...many(8, i => i), 8, 16, 24, 32, 15, 31, 64, random.some(256)]);
        return [`(i32.const ${n})`, n];
    }
    if (kind === "places") {
        if (depth > 1 && random.often(50)) {
            // Places that depend on the inputs
            const [text, value] = expression("v128", 1), bits = random.one([1, 3, 7, 15, 20, 31]);
            return [`(v128.and ${text} ${everyByte(Array(16).fill(bits))})`, split(value, 8).map(x => x.and(bits))];
        }
        const places = random.one([many(16, () => random.some(20)), many(16, i => i % 2 ? 255 : 3), many(16, i => i < 11 ? i + 5 : 255)]);
        return [everyByte(places), places];
    }
    if (kind === "relaxed places" && random.often(50)) {
        const places = random.one([many(16, () => random.one([...many(16, i => i), 128, 255])), many(16, i => i < 11 ? i + 5 : 255)]);
        return [everyByte(places), places];
    }
    if (LIMITED[kind] || kind === "relaxed places") {
        const [operation, number] = LIMITED[kind] ?? ["and", random.one([0x01010101, 0x0f0f0f0f, 0x8f8f8f8f])], [text, value] = expression("v128", depth - 1);
        const found = value[operation](joined(Array(4).fill(BitVecVal(number, 32))));
        return [`(v128.${operation} ${text} ${everyWord(number)})`, kind === "relaxed places" ? split(found, 8) : found];
    }
    if (kind === "fitting floats") {
        // Less than 2^30, times 0.375
        const [text, value] = expression("v128", depth - 1);
        return [`(f32x4.mul (f32x4.convert_i32x4_s (i32x4.shr_s ${text} (i32.const 1))) ${everyWord(0x3ec00000)})`,
            joined(split(value, 32).map(x => asBits(fpMul(RNE(), fpSignedToFP(RNE(), x.shr(1)), FPVal(0.375)))))];
    }
    if (kind.startsWith("mask")) return apply(`${kind.split(" ").at(-1)}${random.one([".lt_s", ".eq"])}`, depth - 1);
    if (kind === "divisor") {
        const value = random.one([1, 2, 3, 5, 7, 10, 255, 256, 65535, 2 ** 31 - 1]);
        return [`(${name.slice(0, 3)}.const ${value})`, value];
    }
    return expression(kind, depth - 1);
}

/** An instruction with random operands, or with these as the first ones */
function apply(name, depth, ...first) {
    const { takes, choose, f } = INSTRUCTIONS.get(name), numbers = choose();
    const operands = takes.map((kind, i) => first[i] ?? operand(kind, name, depth)), values = operands.map(([, value]) => value);
    let texts = operands.map(([text]) => text), plain = numbers;
    if (name.includes(".load")) {
        let start = "(local.get $0)", offset = numbers[0];
        if (depth > 1 && random.often(50)) {
            // An index that depends on the inputs, with some bits of a number
            const [text, value] = expression("i32", 1), bits = random.one([1, 3, 7, 6, 12, 28, 32, 56]);
            offset = random.some(INPUTS - 15 - bits);
            start = `(i32.add ${start} (i32.and ${text} (i32.const ${bits})))`;
            numbers[0] = value.and(bits).add(offset);
        }
        [plain, texts] = [[`offset=${offset}`, ...numbers.slice(1)], [start, ...texts]];
    } else if (name.includes(".store")) {
        texts = ["(local.get $1)", ...texts];
    }
    return [`(${[name, ...plain, ...texts].join(" ")})`, f(numbers, ...values)];
}

const isStore = name => name.includes(".store");

/** A module with programs for each instruction, and their results */
function moduleOf(count) {
    const functions = [], results = new Map();
    const program = (title, name, [text, value]) => {
        const { gives } = INSTRUCTIONS.get(name), body = isStore(name) ? text : `(${gives === "floats" ? "v128" : gives}.store (local.get $1) ${text})`;
        functions.push(` (func $${title} (param $0 i32) (param $1 i32)\n  ${body}\n )`);
        results.set(title, value);
    };
    for (const name of INSTRUCTIONS.keys()) for (let i = 0; i < count; i++) program(`${name}.${i}`, name, apply(name, [1, 1, 2, 3][i % 4]));
    // Two zeros with different signs are equal, but not the same.
    const zeros = ["0", "-0"].map(text => floatConstant("v128", text)), given = apply("f32x4.convert_i32x4_s", 1);
    for (const name of ["f32x4.pmin", "f32x4.pmax"]) {
        for (const [i, both] of [zeros, zeros.toReversed(), [given, zeros[1]], [zeros[1], given]].entries()) program(`${name}.zeros.${i}`, name, apply(name, 1, ...both));
    }
    for (const kind of Object.keys(SIZES)) {
        for (let i = 0; i < count; i++) {
            // An if that only sets variables, which symbolic.mjs can treat like a select
            const [[a, x], [b], [c], [choice, condition]] = [kind, kind, kind, "i32"].map(kind => expression(kind, 1)), title = `${kind}.if.${i}`;
            const both = `(if (result ${kind}) ${choice} (then (local.set $a ${a}) (local.tee $b ${b})) (else (local.tee $a ${c})))`;
            const text = `(${kind}.store (local.get $1) (${kind}.xor (${kind}.xor ${both} (local.get $a)) (local.get $b)))`;
            functions.push(` (func $${title} (param $0 i32) (param $1 i32) (local $a ${kind}) (local $b ${kind})\n  ${text}\n )`);
            results.set(title, If(condition.ne(0), x, 0));
        }
    }
    const start = ["(module", " (global $__stack_pointer (mut i32) (i32.const 66560))", ' (memory $0 258 258)', ' (export "memory" (memory $0))'];
    return { text: [...start, ...[...results.keys()].map(title => ` (export "${title}" (func $${title}))`), ...functions, ")", ""].join("\n"), results };
}

// The same programs in each thread
let programs;
function allPrograms() {
    if (!programs) {
        random.seed("programs");
        const { text, results } = moduleOf(8);
        programs = { module: new Module(text), text, results };
    }
    return programs;
}

/** Whether z3 has proven that a program does what its definition says, and some runs of it. If that was too hard, these runs
 * are what was compared. */
export function work(title) {
    const { module, results } = allPrograms(), value = results.get(title), { size } = value;
    const inputs = many(INPUTS, input);
    // There is one way through each program.
    const execute = (inputs, Kind) => {
        const [machine] = run(module, title, m => {
            m.joined = true;
            m.write(IN, inputs);
            return [IN, OUT];
        }, decisions => new Kind(module, decisions));
        return machine;
    };
    random.seed(title);
    const machine = execute(inputs, Recorder);
    if (machine.written.size !== size / 8 || !many(size / 8, i => OUT + i).every(i => machine.written.has(i))) {
        return { failure: `${title} stores ${machine.written.size} bytes instead of ${size / 8}` };
    }
    const [found] = machine.read(OUT, 1, size), withSigns = (x, sign) => substitute(x, [...variablesOf(x)].filter(x => x.name.startsWith("sign")).map(x => [x, sign]));
    const [positive, negative] = [0, 1].map(sign => withSigns(found, BitVecVal(sign, 1)));
    using solver = new Solver([...machine.used].some(name => name.startsWith("f32")) ? "QF_BVFP" : "QF_BV", 1_000_000);
    solver.add(positive.ne(value));
    const answer = solver.check();
    if (answer === "sat") return { failure: `${title} is not what its definition says: ${found} for ${inputs.map(x => solver.value(x))}` };
    rehearse(machine);
    // Engines choose the sign of what is not a number.
    machine.rehearsals = machine.rehearsals.filter(({ values }) => isTrue(simplify(substitute(positive.eq(negative), values))));
    for (const { values } of machine.rehearsals) {
        const exact = simplify(substitute(value, values));
        // Known inputs take other ways through symbolic.mjs.
        const again = execute(inputs.map(x => values.has(x) ? Number(values.get(x).value) : 0), Recorder);
        for (const result of [substitute(found, values), ...again.read(OUT, 1, size)]) {
            if (simplify(withSigns(result, BitVecVal(0, 1))) !== exact) return { failure: `${title} is not what its definition says for ${[...values].map(([x, value]) => `${x} = ${value}`)}` };
        }
    }
    return { isProven: answer === "unsat", runs: recorded(machine, "PROGRAMS") };
}

async function main([directory]) {
    const { text, results } = allPrograms(), runs = [];
    let proven = 0;
    for await (const [, { failure, isProven, runs: more }] of answers(import.meta.url, [...results.keys()])) {
        if (failure) {
            console.error(failure);
            process.exit(1);
        }
        proven += isProven;
        runs.push(...more);
    }
    writeFileSync(`${directory}/PROGRAMS.wat`, text);
    writeFileSync(`${directory}/runs.json`, JSON.stringify(runs));
    console.log(`${INSTRUCTIONS.size} instructions do what their definitions say in ${proven} random programs for all inputs, and in ${results.size - proven} programs, `
        + "which are too hard for z3, for some.");
}

if (import.meta.main) await main(process.argv.slice(2));
