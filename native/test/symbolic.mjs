// Execute functions of a Wasm module with unknown data in memory.
//
// Addresses, sizes and options are numbers, samples are z3 variables. After the run, the memory holds formulas for the
// results. Where a branch depends on the data, run() follows both ways and yields each one with its condition.
//
// The module comes as the text that wasm-dis prints. A value of the code is known or a term. A known one is a number if
// it has up to 32 bits, and a BigInt if it has 64. A v128 is a list of 16 bytes. A byte is a number or a Part, the byte
// i of a term, so that terms stay whole when shuffles move their bytes. What is known about terms are BigInts.
//
// terms.mjs, ranges.mjs and instructions.mjs check this file, prove.mjs uses it.
import {
    And, BitVec, BitVecVal, BoolVal, Concat, Extract, FPVal, FreshConst, If, LShR, Not, Op, Or, RNE, RTZ, RotateLeft, RotateRight, SRem, SignExt, Solver, Sum,
    UDiv, UGE, UGT, ULT, URem, ZeroExt, BitVecSort, cache, fpAbs, fpAdd, fpBVToFP, fpDiv, fpEQ, fpGEQ, fpGT, fpIsNaN, fpLEQ, fpLT, fpMul, fpNEQ, fpNeg,
    fpSignedToFP, fpSqrt, fpSub, fpToIEEEBV, fpToSBV, fpToUBV, fpUnsignedToFP, isFalse, isFloatNumber, isNaNumber, isTerm, isTrue, simplify, substitute,
} from "./z3.mjs";

const TOKEN = /;;[^\n]*|([()])|("(?:[^"\\]|\\.)*")|([^\s()";]+)/g;
const NAMED = { t: 9, n: 10, r: 13 };
const STACK = 65536; // emcc's default
/** Where proofs put what a function gets and makes, far behind everything that belongs to a module */
export const IN = 0x100000, ABOVE = 0x110000, MORE = 0x120000, OUT = 0x130000, LAST = 0x140000;
const MOST_ROUNDS = 1 << 18; // of all loops in one run

/** Why nobody can say what the code does */
export class Stuck extends Error {}

function parse(text) {
    const stack = [[]];
    for (const [, paren, string, atom] of text.matchAll(TOKEN)) {
        if (paren === "(") stack.push([]);
        else if (paren) {
            const done = stack.pop();
            stack.at(-1).push(done);
        } else if (string) stack.at(-1).push(bytesIn(string.slice(1, -1)));
        else if (atom) stack.at(-1).push(atom);
    }
    return stack[0][0];
}

// The bytes of a string, which has some of them as two digits
function bytesIn(text) {
    const bytes = [];
    for (const [all, hex, other] of text.matchAll(/\\([0-9a-f]{2})|\\(.)|[^\\]/gs)) bytes.push(hex ? parseInt(hex, 16) : other ? NAMED[other] ?? other.charCodeAt(0) : all.charCodeAt(0));
    return bytes;
}

function big(text) {
    const value = BigInt(text.replace(/_|^[+-]/g, ""));
    return text[0] === "-" ? -value : value;
}

const number = text => Number(big(text));

/* ---- Terms ----
 *
 * Two ways to calculate the same number should lead to the same term, so that z3 has less to do. So sums become as wide
 * as the sum that they end up in, and limits disappear where a value cannot exceed them. */

/** The byte i of a term */
class Part {
    constructor(term, i) {
        this.term = term;
        this.i = i;
    }
}

export const isKnown = value => typeof value === "number" || typeof value === "bigint";
export const term = (value, bits) => isKnown(value) ? BitVecVal(value, bits) : value;

// A constant as a value of the code
const known = (value, bits) => bits <= 32 ? Number(value) : value;

const sum = values => values.reduce((a, b) => a + b, 0n);
const product = values => values.reduce((a, b) => a * b, 1n);
export const lower = (a, b) => a < b ? a : b, higher = (a, b) => a > b ? a : b;
const min = values => values.reduce(lower), max = values => values.reduce(higher);
const bitLength = x => x ? x.toString(2).length : 0;
const bitCount = x => x.toString(2).replaceAll("0", "").length;

const BOUNDS = cache();

/** The largest unsigned value that a term can have, or a larger one */
export function most(value) {
    let found = BOUNDS.get(value);
    if (found === undefined) {
        const exact = exactMost(value), limit = (1n << BigInt(value.size)) - 1n;
        BOUNDS.set(value, found = exact === null ? limit : lower(exact, limit));
    }
    return found;
}

/** The same for the exact result of the last operation, which can be too large for the term. Null if there is no rule
 * for this operation. */
export function exactMost(value) {
    const { kind, parts } = value;
    if (value.value !== null) return value.value;
    if (kind === Op.ZERO_EXT) return most(parts[0]);
    if (kind === Op.CONCAT) return parts.reduce((high, part) => (high << BigInt(part.size)) + most(part), 0n);
    if (kind === Op.ITE) return higher(most(parts[1]), most(parts[2]));
    if (kind === Op.BADD) return sum(parts.map(most));
    if (kind === Op.BMUL) return product(parts.map(most));
    if (kind === Op.BLSHR && parts[1].value !== null) return most(parts[0]) >> parts[1].value;
    if (kind === Op.BUDIV && parts[1].value) return most(parts[0]) / parts[1].value;
    if (kind === Op.BSHL && parts[1].value !== null) return most(parts[0]) << lower(parts[1].value, BigInt(value.size));
    if (kind === Op.BAND) return min(parts.map(most));
    if (kind === Op.EXTRACT && value.params[1] === 0) return most(parts[0]);
    return null;
}

const FLOORS = cache();

/** The smallest unsigned value that a term can have, or a smaller one */
export function least(value) {
    let found = FLOORS.get(value);
    if (found === undefined) FLOORS.set(value, found = fits(value, false) ? exactLeast(value) : 0n);
    return found;
}

function exactLeast(value) {
    const { kind, parts } = value;
    if (value.value !== null) return value.value;
    if (kind === Op.CONCAT) return parts.reduce((high, part) => (high << BigInt(part.size)) + least(part), 0n);
    if (kind === Op.ITE) return lower(least(parts[1]), least(parts[2]));
    if (kind === Op.BADD) return sum(parts.map(least));
    // The result fits, so nothing is above the bits.
    if (kind === Op.ZERO_EXT || kind === Op.EXTRACT && value.params[1] === 0) return least(parts[0]);
    return 0n;
}

const SPANS = cache();

/** The least and the largest signed value that a term can have, or a wider range */
export function span(value) {
    let found = SPANS.get(value);
    if (found === undefined) {
        const half = 1n << BigInt(value.size - 1);
        SPANS.set(value, found = fits(value, true) ? exactSpan(value) : [-half, half - 1n]);
    }
    return found;
}

/** Say what the general rules don't see: the range with a sign, and the limits without one */
export function setRange(value, signed, highest, lowest) {
    SPANS.set(value, signed);
    if (highest !== undefined) BOUNDS.set(value, highest);
    if (lowest !== undefined) FLOORS.set(value, lowest);
}

/** Whether a term certainly has the exact result of its last operation, as a number with a sign or without one */
export function fits(value, signed) {
    const size = BigInt(value.size);
    if (signed) {
        const exact = exactSpan(value), half = 1n << size - 1n;
        return exact !== null && -half <= exact[0] && exact[1] < half;
    }
    const exact = exactMost(value);
    return exact !== null && exact < 1n << size;
}

/** The range of the exact result of the last operation, which can be too large for the term. Null if there is no rule
 * for this operation. */
export function exactSpan(value) {
    const { kind, parts } = value, half = 1n << BigInt(value.size - 1);
    if (value.value !== null) return [value.signed, value.signed];
    if (most(value) < half) return [0n, most(value)];
    if (kind === Op.SIGN_EXT) return span(parts[0]);
    if (kind === Op.CONCAT) {
        let [low, high] = span(parts[0]);
        for (const part of parts.slice(1)) [low, high] = [low << BigInt(part.size), (high << BigInt(part.size)) + most(part)];
        return [low, high];
    }
    if (kind === Op.ITE) {
        const [yes, no] = parts.slice(1).map(span);
        return [lower(yes[0], no[0]), higher(yes[1], no[1])];
    }
    if (kind === Op.BADD) {
        const spans = parts.map(span);
        return [sum(spans.map(([low]) => low)), sum(spans.map(([, high]) => high))];
    }
    if (kind === Op.BSUB) {
        const [[low, high], ...spans] = parts.map(span);
        return [low - sum(spans.map(([, high]) => high)), high - sum(spans.map(([low]) => low))];
    }
    if (kind === Op.BNEG) {
        const [low, high] = span(parts[0]);
        return [-high, -low];
    }
    if (kind === Op.BMUL) {
        let low = 1n, high = 1n;
        for (const part of parts) {
            const ends = [low, high].flatMap(x => span(part).map(y => x * y));
            [low, high] = [min(ends), max(ends)];
        }
        const isSquare = parts.length === 2 && parts[0] === parts[1];
        return [isSquare ? higher(low, 0n) : low, high];
    }
    if (kind === Op.BSHL && parts[1].value !== null) return span(parts[0]).map(end => end << lower(parts[1].value, BigInt(value.size)));
    if (kind === Op.BASHR && parts[1].value !== null) return span(parts[0]).map(end => end >> parts[1].value);
    // Like here, a quotient is rounded towards zero.
    if (kind === Op.BSDIV && parts[1].value && parts[1].value < half) return span(parts[0]).map(end => end / parts[1].value);
    if (kind === Op.EXTRACT && value.params[1] === 0) return span(parts[0]);
    return null;
}

/** The bits that can be 1, or more */
export function settable(value) {
    const below = (1n << BigInt(bitLength(most(value)))) - 1n;
    return (knownBits(value, settable, (a, b) => a | b) ?? below) & below;
}

/** The bits that are 1 whatever the inputs are, or fewer */
export function alwaysSet(value) {
    return knownBits(value, alwaysSet, (a, b) => a & b) ?? 0n;
}

/** Those of one kind, if the bits of the parts show them */
function knownBits(value, bits, either) {
    const { kind, parts } = value, all = (1n << BigInt(value.size)) - 1n;
    if (value.value !== null) return value.value;
    if (kind === Op.ZERO_EXT) return bits(parts[0]);
    if (kind === Op.CONCAT) return parts.reduce((high, part) => high << BigInt(part.size) | bits(part), 0n);
    if (kind === Op.BAND) return parts.map(bits).reduce((a, b) => a & b);
    if (kind === Op.BOR) return parts.map(bits).reduce((a, b) => a | b);
    if (kind === Op.ITE) return either(bits(parts[1]), bits(parts[2]));
    if (kind === Op.EXTRACT) return bits(parts[0]) >> BigInt(value.params[1]) & all;
    if (kind === Op.BSHL && parts[1].value !== null) return bits(parts[0]) << lower(parts[1].value, BigInt(value.size)) & all;
    if (kind === Op.BLSHR && parts[1].value !== null) return bits(parts[0]) >> parts[1].value;
    return null;
}

/** The lowest bits of a value */
export function lowest(value, bits) {
    while (value.size > bits && [Op.CONCAT, Op.ZERO_EXT, Op.SIGN_EXT].includes(value.kind) && value.parts.at(-1).size >= bits) value = value.parts.at(-1);
    return value.size === bits ? value : Extract(bits - 1, 0, value);
}

/** The sums in a term which are not a part of another one */
function sumsIn(value) {
    return value.kind === Op.BADD ? [value] : value.parts.flatMap(sumsIn);
}

const SPREAD = { [Op.BADD]: (a, b) => a.add(b), [Op.BMUL]: (a, b) => a.mul(b), [Op.BSUB]: (a, b) => a.sub(b) };

/** A wider value. Sums and products that certainly fit are taken apart. */
export function extended(value, bits, signed = false) {
    value = term(value, 8);
    const { size, kind, parts } = value;
    signed = signed && span(value)[0] < 0n;
    if (kind === Op.ZERO_EXT) return extended(parts[0], bits);
    if (kind === Op.EXTRACT && value.params[1] === 0 && fits(value, signed)) return parts[0].size >= bits ? lowest(parts[0], bits) : extended(parts[0], bits, signed);
    if (SPREAD[kind] && fits(value, signed)) return parts.map(part => extended(part, bits, signed)).reduce(SPREAD[kind]);
    return (signed ? SignExt : ZeroExt)(bits - size, value);
}

/** The byte i of a term, from the smallest part that has it */
function byte(value, i) {
    if (8 * i >= value.size) throw new RangeError(`a term with ${value.size} bits has no byte ${i}`);
    const { kind, parts } = value;
    if (value.value !== null) return Number(value.value >> BigInt(8 * i) & 255n);
    if (kind === Op.EXTRACT && value.params[1] % 8 === 0) return byte(parts[0], i + value.params[1] / 8);
    if ((kind === Op.BSHL || kind === Op.BLSHR) && parts[1].value !== null && parts[1].value % 8n === 0n) {
        // A shift by more than the size leaves nothing.
        const count = Number(lower(parts[1].value, BigInt(value.size))), place = i + (kind === Op.BLSHR ? count : -count) / 8;
        return 0 <= place && place < value.size / 8 ? byte(parts[0], place) : 0;
    }
    if (kind === Op.CONCAT || kind === Op.ZERO_EXT) {
        let low = 0;
        for (const part of parts.toReversed()) {
            if ((low | part.size) % 8 === 0 && low <= 8 * i && 8 * i < low + part.size) return byte(part, i - low / 8);
            low += part.size;
        }
    }
    return most(value) < 1n << BigInt(8 * i) ? 0 : new Part(value, i);
}

/** The bytes of a value, the lowest one first */
export function split(value, count) {
    if (typeof value === "number") return Array.from({ length: count }, (_, i) => i < 4 ? value >>> 8 * i & 255 : 0);
    if (typeof value === "bigint") return Array.from({ length: count }, (_, i) => Number(value >> BigInt(8 * i) & 255n));
    return Array.from({ length: count }, (_, i) => byte(value, i));
}

/** Whether two bytes are equal at first sight */
function same(a, b) {
    return a === b || a instanceof Part && b instanceof Part && a.i === b.i && a.term === b.term;
}

/** How many bytes come from the same term as the first one, in its order */
function runOf(parts) {
    const { term, i } = parts[0];
    let count = 1;
    while (count < parts.length && parts[count].term === term && parts[count].i === i + count) count++;
    return count;
}

/** How many bytes come from the start of a single term in each value, or 1 */
function commonRun(values) {
    const counts = new Set(values.map(parts => typeof parts[0] === "number" || parts[0].i ? 1 : runOf(parts)));
    return counts.size > 1 ? 1 : [...counts][0];
}

/** One value from bytes */
export function join(parts) {
    if (parts.every(part => typeof part === "number")) {
        if (parts.length <= 4) return parts.reduceRight((high, part) => high * 256 + part, 0);
        return parts.reduceRight((high, part) => high << 8n | BigInt(part), 0n);
    }
    const bits = 8 * parts.length;
    let filled = parts.length;
    while (parts[filled - 1] === 0) filled--;
    if (parts[0].i === 0 && runOf(parts.slice(0, filled)) === filled) {
        const value = parts[0].term;
        if (filled === parts.length || most(value) < 1n << BigInt(8 * filled)) return value.size >= bits ? lowest(value, bits) : extended(value, bits);
    }
    if (filled < parts.length) return extended(join(parts.slice(0, filled)), bits);
    const pieces = [];
    while (parts.length) {
        let count = parts.findIndex(part => typeof part !== "number");
        if (count) {
            if (count < 0) count = parts.length;
            pieces.push(BitVecVal(join(parts.slice(0, count)), 8 * count));
        } else {
            const { term: whole, i: low } = parts[0];
            count = runOf(parts);
            pieces.push(whole.size === 8 * count ? whole : Extract(8 * (low + count) - 1, 8 * low, whole));
        }
        parts = parts.slice(count);
    }
    return Concat(pieces.reverse());
}

/** Saturate a signed value to a narrower one. */
export function clamp(value, bits, signed) {
    const size = BigInt(bits), [low, high] = signed ? [-1n << size - 1n, (1n << size - 1n) - 1n] : [0n, (1n << size) - 1n];
    let [smallest, largest] = span(value);
    // This is about numbers without a sign. A negative one would be above all others.
    if (smallest >= 0n) smallest = higher(smallest, least(value));
    if (low <= smallest && largest <= high) return lowest(value, bits);
    if (largest <= low || smallest >= high) return BitVecVal(largest <= low ? low : high, bits);
    const limited = If(value.lt(low), low, If(value.gt(high), high, value));
    // The general rules don't see that these conditions limit the value.
    setRange(limited, [low, high], ...signed ? [] : [high, higher(smallest, 0n)]);
    return lowest(limited, bits);
}

/** The smaller or the larger one of two numbers with signs */
export function oneOf(value, end, a, b) {
    // The general rules only know that it is one of them.
    const [x, y] = [span(a), span(b)];
    SPANS.set(value, [end(x[0], y[0]), end(x[1], y[1])]);
    return value;
}

let keepsLimits = false;

/** Whether smallerOf() says how large its result can be. join() leaves zeros out because of that, and z3 has to compare to find
 * them again. That is too hard for it in the products of svg_row(), so only proofs with KEEP_LIMITS do this. */
export function keepLimits(on) {
    keepsLimits = on;
}

/** The smaller one of two numbers without signs */
export function smallerOf(a, b) {
    [a, b] = ordered(a, b);
    const value = If(ULT(a, b), a, b);
    // The general rules only know that it is one of them.
    if (keepsLimits) BOUNDS.set(value, lower(most(a), most(b)));
    return value;
}

/** A number without its sign. Only the lowest one keeps it. */
export function absolute(a) {
    const result = If(a.lt(0), a.neg(), a), [low, high] = span(a);
    // The general rules don't see that the condition limits the value.
    if (low > -1n << BigInt(a.size - 1)) setRange(result, [higher(low, 0n), higher(-low, high)], higher(-low, high));
    return result;
}

/** The same order for the same kinds of terms, so that equal results look like that. Names don't matter: all pixels have
 * to look the same. */
function ordered(a, b) {
    const x = a.value !== null, y = b.value !== null;
    return x > y || x === y && a.kind > b.kind ? [b, a] : [a, b];
}

/** Code without vectors can calculate with two numbers of 16 bits in one of 32. This gives both, the lower one first, or null
 * if a term doesn't look like that. */
function halvesOf(value) {
    if (value.size !== 32) return null;
    let parts;
    if (value.kind === Op.BAND && value.parts.length === 2 && value.parts.some(part => part.value === 0xff00ffn)) {
        parts = split(value.parts.find(part => part.value !== 0xff00ffn), 4).map((part, i) => i % 2 ? 0 : part);
    } else if (value.kind === Op.CONCAT || value.kind === Op.ZERO_EXT || value.value !== null) parts = split(value, 4);
    else return null;
    const halves = [parts.slice(0, 2), parts.slice(2)].map(half => term(join(half), 16));
    return halves.some(half => half.value === 0n) ? null : halves;
}

/** The same operation for both halves, if no result has more than 16 bits */
function forHalves(a, b, operation, together) {
    const fit = a.every((half, i) => together(most(half), most(b[i])) < 1n << 16n);
    return fit ? Concat(a.map((half, i) => operation(half, b[i])).reverse()) : null;
}

export function add(a, b) {
    [a, b] = ordered(a, b);
    if (b.value === 0n) return a;
    // Something for the highest byte of a pixel, if that is known: the others stay as they are.
    if (a.size === 32 && a.value === null && b.value !== null && !(b.value & 0xffffffn)) {
        const top = simplify(Extract(31, 24, a));
        if (top.value !== null) return simplify(Concat(BitVecVal(top.value + (b.value >> 24n) & 255n, 8), Extract(23, 0, a)));
    }
    const halves = a.value === null ? [a, b].map(halvesOf) : [null];
    return halves.every(Boolean) && forHalves(...halves, add, (x, y) => x + y) || a.add(b);
}

/** With all bits of the sign, (a ^ b) - b is a or -a. */
export function subtract(a, b) {
    if (a.kind === Op.BXOR && b.kind === Op.BASHR && b.parts[1].value === BigInt(b.size - 1)) {
        const others = a.parts.filter(part => part !== b);
        if (others.length === 1 && a.parts.length === 2) return If(b.parts[0].lt(0), others[0].neg(), others[0]);
    }
    return a.sub(b);
}

export function multiply(a, b) {
    [a, b] = ordered(a, b);
    if (b.value === 0n || b.value === 1n) return b.value ? a : b;
    for (const [x, factor] of [[a, b], [b, a]]) {
        const halves = x.value === null && most(factor) < 1n << 16n ? halvesOf(x) : null;
        const found = halves && forHalves(halves, Array(2).fill(lowest(factor, 16)), multiply, (x, y) => x * y);
        if (found) return found;
    }
    return a.mul(b);
}

/** A sum or difference with more bits, then limited */
const saturated = (operation, signed) => (a, b) => clamp(operation(extended(a, 2 * a.size, signed), extended(b, 2 * a.size, signed)), a.size, signed);

/** How many zeros there are in front of the first bit that is set. first: whether to start with the lowest bit */
function counted(value, first) {
    const bits = value.size;
    let result = BitVecVal(bits, bits);
    for (let at = bits - 1; at >= 0; at--) {
        const i = first ? at : bits - 1 - at;
        const bit = simplify(Extract(i, i, value)); // Nothing behind a bit that is always 1 counts, which limits the result.
        result = bit.value === null ? If(bit.eq(1), BitVecVal(at, bits), result) : bit.value ? BitVecVal(at, bits) : result;
    }
    return result;
}

/** Whether these bytes are zero, or else the opposite answer. The condition is only about those that can be something
 * else. */
function zero(parts, answer = true) {
    parts = parts.filter(part => part !== 0);
    if (!parts.length || parts.some(isKnown)) return BoolVal(!parts.length === answer);
    return answer ? join(parts).eq(0) : join(parts).ne(0);
}

/** Whether a == b, or else the opposite answer */
function equal(a, b, answer = true) {
    if (b.value === 0n) return least(a) ? BoolVal(!answer) : zero(split(a, a.size / 8), answer);
    if (least(a) > most(b) || least(b) > most(a)) return BoolVal(!answer);
    return answer ? a.eq(b) : a.ne(b);
}

/** a > b for numbers without a sign. Often, only the highest bytes matter. */
function larger(a, b) {
    const limit = b.value ?? 0n, bits = bitLength(limit);
    if (bits && bits % 8 === 0 && (limit & limit + 1n) === 0n) return zero(split(a, a.size / 8).slice(bits / 8), false);
    return least(a) > most(b) ? BoolVal(true) : most(a) <= least(b) ? BoolVal(false) : UGT(a, b);
}

function atLeast(a, b) {
    return least(a) >= most(b) ? BoolVal(true) : most(a) < least(b) ? BoolVal(false) : UGE(a, b);
}

/** How many bits are set */
function ones(value) {
    return Sum(Array.from({ length: value.size }, (_, i) => ZeroExt(value.size - 1, Extract(i, i, value))));
}

export function flag(condition, bits, yes = 1) {
    if (isTrue(condition) || isFalse(condition)) return BitVecVal(isTrue(condition) ? yes : 0, bits);
    return If(condition, BitVecVal(yes, bits), BitVecVal(0, bits));
}

const mask = (condition, bits) => flag(condition, bits, -1);

/** Whether a number is not zero. For flag(), this is its condition. */
export function truth(value) {
    if (value.kind === Op.ITE && value.parts[2].value === 0n && value.parts[1].value) return value.parts[0];
    return value.ne(0);
}

/** Whether a number is not zero, if this is the same for all inputs. Otherwise null */
function decided(value) {
    if (isKnown(value)) return !!value;
    const known = simplify(truth(value));
    return isTrue(known) ? true : isFalse(known) ? false : null;
}

/** The condition if a byte comes from mask() */
function conditionOf(part) {
    if (part instanceof Part && part.term.kind === Op.ITE) {
        const [condition, yes, no] = part.term.parts;
        if (no.value === 0n && yes.signed === -1n) return condition;
    }
    return null;
}

/* ---- Floats ----
 *
 * A float is its 32 bits, like in memory and in vectors. What they mean is known if a calculation has made them. z3
 * rounds like IEEE 754 says. */

const REALS = cache();

/** Reinterpret a nonnegative input below two. Its top two bits
 * are zero, so it cannot carry an infinity or a NaN payload. */
export function lowFloat(input) {
    if (input.size !== 30) throw new Error("a low float needs thirty bits");
    const value = ZeroExt(2, input);
    REALS.set(value, fpBVToFP(value));
    return value;
}
const view = new DataView(new ArrayBuffer(4));

/** The number that some bits mean, and the bits of the nearest float */
function numberOf(bits) {
    view.setUint32(0, bits);
    return view.getFloat32(0);
}

function bitsFor(x) {
    view.setFloat32(0, x);
    return view.getUint32(0);
}

/** The number that these bits mean */
function real(bits) {
    if (isKnown(bits)) return simplify(fpBVToFP(BitVecVal(bits, 32)));
    if (!REALS.has(bits)) throw new Stuck("nobody knows which float this is");
    return REALS.get(bits);
}

/** The bits of what was calculated from these inputs. If it is not a number, the specification leaves its sign open. No
 * calculation here has others. */
function bitsOf(x, inputs = []) {
    if (inputs.length && inputs.every(isFloatNumber)) {
        x = simplify(x);
        if (!isNaNumber(x)) return Number(simplify(fpToIEEEBV(x)).value);
    }
    let result = fpToIEEEBV(x);
    if (inputs.length) result = If(fpIsNaN(x), Concat(FreshConst(BitVecSort(1), "sign"), BitVecVal(0x7fc00000, 31)), result);
    REALS.set(result, x);
    return result;
}

/** The bits of a constant */
function floatNumber(text) {
    const sign = text[0] === "-" ? 2 ** 31 : 0;
    text = text.replace(/^[+-]/, "");
    if (text.startsWith("nan")) return sign + 0x7f800000 + (text.includes(":") ? Number(text.slice(4)) : 1 << 22);
    const hex = /^0x([0-9a-f]+)\.?([0-9a-f]*)(?:p([+-]?\d+))?$/i.exec(text);
    // As a double, a number with up to 13 digits is exact, so it is only rounded once.
    if (hex && hex[1].length + hex[2].length > 13) throw new Stuck(`${text} has too many digits`);
    const x = hex ? parseInt(hex[1] + hex[2], 16) * 2 ** (Number(hex[3] ?? 0) - 4 * hex[2].length) : text === "inf" ? Infinity : Number(text);
    if (Number.isNaN(x)) throw new Stuck(`${text} is no number`);
    return sign + bitsFor(x);
}

const pseudo = compare => (a, b) => If(compare(a, b), b, a);
export const FLOATS = {
    add: (a, b) => fpAdd(RNE(), a, b), sub: (a, b) => fpSub(RNE(), a, b), mul: (a, b) => fpMul(RNE(), a, b), div: (a, b) => fpDiv(RNE(), a, b),
    sqrt: a => fpSqrt(RNE(), a), neg: fpNeg, abs: fpAbs, pmin: pseudo((a, b) => fpLT(b, a)), pmax: pseudo(fpLT),
};
const COMPARE_FLOATS = { eq: fpEQ, ne: fpNEQ, lt: fpLT, gt: fpGT, le: fpLEQ, ge: fpGEQ };
// The same for numbers, which is faster. A double has more than twice as many bits as a float, so rounding once more
// changes nothing.
const FAST = {
    add: (a, b) => a + b, sub: (a, b) => a - b, mul: (a, b) => a * b, div: (a, b) => a / b, neg: a => -a, abs: Math.abs,
    pmin: (a, b) => b < a ? b : a, pmax: (a, b) => a < b ? b : a,
};
const COMPARE_FAST = { eq: (a, b) => a === b, ne: (a, b) => a !== b, lt: (a, b) => a < b, gt: (a, b) => a > b, le: (a, b) => a <= b, ge: (a, b) => a >= b };

/** The bits of a result that is a finite number, or null */
function fast(name, ...values) {
    let result;
    if (name.startsWith("convert_i32")) result = name.endsWith("s") ? values[0] | 0 : values[0];
    else if (FAST[name]) result = FAST[name](...values.map(numberOf));
    else return null;
    return Number.isFinite(Math.fround(result)) ? bitsFor(result) : null;
}

/** One float instruction, or one lane of it */
function calculate(name, values, vector) {
    const allKnown = values.every(isKnown), found = allKnown ? fast(name, ...values) : null;
    if (found !== null) return found;
    if (name.startsWith("convert_i32")) return bitsOf((name.endsWith("s") ? fpSignedToFP : fpUnsignedToFP)(RNE(), values[0]));
    if (COMPARE_FLOATS[name]) {
        if (allKnown) return COMPARE_FAST[name](...values.map(numberOf)) ? vector ? 2 ** 32 - 1 : 1 : 0;
        return (vector ? mask : flag)(COMPARE_FLOATS[name](...values.map(real)), 32);
    }
    values = values.map(real);
    return bitsOf(FLOATS[name](...values), values);
}

/** A float without its fraction, or the nearest number that an i32 can have. What is not a number becomes zero. */
function truncated(bits, signed) {
    const [low, high] = signed ? [-(2 ** 31), 2 ** 31 - 1] : [0, 2 ** 32 - 1];
    if (isKnown(bits)) {
        const x = numberOf(bits);
        return Number.isNaN(x) ? 0 : Math.trunc(Math.min(Math.max(x, low), high)) >>> 0;
    }
    const x = real(bits);
    let result = (signed ? fpToSBV : fpToUBV)(RTZ(), x, 32);
    result = If(fpGEQ(x, FPVal(high + 1)), high, result);
    result = If(fpLT(x, FPVal(low)), low, result);
    return If(fpIsNaN(x), 0, result);
}

const COMPARE = {
    eq: (a, b) => equal(a, b), ne: (a, b) => equal(a, b, false),
    lt_s: (a, b) => a.lt(b), lt_u: (a, b) => larger(b, a), gt_s: (a, b) => a.gt(b), gt_u: larger,
    le_s: (a, b) => a.le(b), le_u: (a, b) => atLeast(b, a), ge_s: (a, b) => a.ge(b), ge_u: atLeast,
};
const SHIFT = { shl: (a, b) => a.shl(b), shr_s: (a, b) => a.shr(b), shr_u: LShR };
const inOrder = f => (a, b) => f(...ordered(a, b));
const BITWISE = {
    and: inOrder((a, b) => a.and(b)), or: inOrder((a, b) => a.or(b)), xor: inOrder((a, b) => a.xor(b)),
    andnot: (a, b) => a.and(b.not()), not: a => a.not(), bitselect: (a, b, choice) => a.and(choice).or(b.and(choice.not())),
};
const DIVISION = {
    div_s: (a, b) => b.value === 1n ? a : a.div(b), div_u: (a, b) => b.value === 1n ? a : UDiv(a, b),
    rem_s: SRem, rem_u: URem,
};
// The same operation, but with something else around its result or its operands
const around = (table, change) => Object.fromEntries(Object.entries(table).map(([name, f]) => [name, change(f)]));
const NUMBERS = {
    add, sub: subtract, mul: multiply, ...DIVISION,
    ...around(SHIFT, shift => (a, b) => shift(a, b.and(a.size - 1))),
    ...around(COMPARE, compare => (a, b) => flag(compare(a, b), 32)),
    rotl: RotateLeft, rotr: RotateRight, eqz: a => flag(Not(truth(a)), 32),
    clz: a => counted(a, false), ctz: a => counted(a, true),
    popcnt: ones,
};
export const LANES = {
    add, sub: subtract, mul: multiply,
    min_s: (a, b) => oneOf(If(a.lt(b), a, b), lower, a, b), max_s: (a, b) => oneOf(If(a.gt(b), a, b), higher, a, b),
    min_u: smallerOf, max_u: (a, b) => If(UGT(a, b), a, b),
    avgr_u: (a, b) => lowest(LShR(add(extended(a, 32), extended(b, 32)).add(1), 1), a.size),
    q15mulr_sat_s: (a, b) => clamp(multiply(extended(a, 32, true), extended(b, 32, true)).add(0x4000).shr(15), 16, true),
    add_sat_s: saturated(add, true), add_sat_u: saturated(add, false),
    sub_sat_s: saturated((a, b) => a.sub(b), true), sub_sat_u: saturated((a, b) => a.sub(b), false),
    neg: a => a.neg(), abs: absolute, popcnt: ones,
    ...around(COMPARE, compare => (a, b) => mask(compare(a, b), a.size)),
};

/** f of values with the same number of bits, as a number if possible */
function applied(f, bits, ...values) {
    const result = f(...values.map(value => term(value, bits)));
    if (values.every(isKnown)) return known(simplify(result).value, result.size);
    const [low, high] = span(result);
    return low === high ? known(BigInt.asUintN(result.size, low), result.size) : result;
}

/** What a CPU may choose. Every lane of every execution gets a new one, so a proof only succeeds if nothing depends on
 * it. */
const free = bits => FreshConst(BitVecSort(bits), "free");

/** The result of a relaxed instruction, whose specification only says what it is under this condition */
function where(condition, value) {
    condition = simplify(condition);
    return isTrue(condition) ? value : If(condition, value, free(value.size));
}

/** It may overflow for the lowest number times itself. */
function relaxedProduct(a, b) {
    const value = LANES.q15mulr_sat_s(a, b);
    return higher(span(a)[0], span(b)[0]) > -32768n ? value : where(Or(a.ne(-32768), b.ne(-32768)), value);
}

/** All bits of a lane have to choose the same. */
function relaxedChoice(a, b, choice) {
    const condition = conditionOf(new Part(choice, 0));
    return condition ? If(condition, a, b) : where(Or(choice.eq(0), choice.eq(-1)), If(choice.eq(0), b, a));
}

/** The sum of two products of bytes. Those of b may count with a sign or without one if they have more than seven bits. */
function relaxedDot(a, b) {
    const [x, y] = [a, b].map(value => split(value, 2).map(part => term(join([part]), 8)));
    const products = x.map((value, i) => multiply(extended(value, 16, true), extended(y[i], 16)));
    return where(b.and(settable(b) & 0x8080n).eq(0), add(...products));
}

/** The number has to fit. */
function relaxedTruncated(bits) {
    const x = real(bits), value = term(truncated(bits, true), 32);
    const fine = And(fpGEQ(x, FPVal(-(2 ** 31))), fpLT(x, FPVal(2 ** 31)));
    // Later, the solver doesn't know anymore where a float is from.
    using solver = new Solver("QF_BVFP", 1_000_000);
    solver.add(Not(fine));
    return solver.check() === "unsat" ? value : where(fine, value);
}

const RELAXED = { relaxed_q15mulr_s: relaxedProduct, relaxed_laneselect: relaxedChoice, relaxed_dot_i8x16_i7x16_s: relaxedDot };

function lanes(vector, bits) {
    const size = bits / 8;
    return Array.from({ length: 16 / size }, (_, i) => join(vector.slice(size * i, size * i + size)));
}

/** f for each lane, or for those of some vectors with the same place */
function each(f, bits, vectors, result = bits) {
    const [first, ...others] = vectors.map(vector => lanes(vector, bits));
    return first.flatMap((x, i) => split(applied(f, bits, x, ...others.map(lane => lane[i])), result / 8));
}

/* ---- Execution ---- */

const TABLES = new Map();

// All bytes of a table, which are the same for each proof with it
function mapBytes(f, count) {
    if (TABLES.get(f)?.length !== count) TABLES.set(f, Array.from({ length: count }, (_, i) => f(i) & 255));
    return TABLES.get(f);
}

/** Addresses from a first one up to an end, which can be used like a Set */
export class Range {
    constructor(start, end) {
        this.start = start;
        this.end = end;
    }

    get size() { return Math.max(this.end - this.start, 0); }
    has(x) { return this.start <= x && x < this.end; }
    *keys() { for (let i = this.start; i < this.end; i++) yield i; }
    [Symbol.iterator]() { return this.keys(); }
}
const from = (start, count) => new Range(start, start + count);

// Where a branch goes: to the end of the block with this label, or of the function if there is none
class Branch {
    constructor(label, value = null) {
        this.label = label;
        this.value = value;
    }
}

/** The functions and the static data of a module. The text comes from wasm-dis, and the map from the linker. seen has the
 * functions that somebody got from function(), because the result of a proof depends on these. */
export class Module {
    #functions = new Map();
    seen = new Set();
    globals = new Map();
    data = new Map();
    table = new Map();
    constants = new Range(0, 0);
    variables = new Map();

    constructor(text, map = "") {
        for (const item of parse(text).slice(2)) {
            const [kind, name] = item;
            if (kind === "func" && item.length > 1 && Array.isArray(item.at(-1))) this.#functions.set(name, item.slice(2));
            else if (kind === "global") this.globals.set(name, number(item[3][1]));
            else if (kind === "data" || kind === "elem") {
                const start = number(item.find(x => Array.isArray(x) && String(x[0]).endsWith(".const"))[1]);
                if (kind === "data") item.at(-1).forEach((byte, i) => this.data.set(start + i, byte));
                // The functions that pointers can mean
                else item.slice(2).filter(x => typeof x === "string" && x[0] === "$").forEach((name, i) => this.table.set(start + i, name));
            }
        }
        // The static data comes first, then the stack, which grows down.
        const end = this.globals.get("$__stack_pointer") ?? STACK;
        this.stack = new Range(end - STACK, end);
        for (const [, start, size, name] of map.matchAll(/^ *([0-9a-f]+) +[0-9a-f]+ +([0-9a-f]+) +(.*)$/gm)) {
            const place = from(parseInt(start, 16), parseInt(size, 16)), variable = /\(\.(?:rodata|data|bss)\.(.*)\)$/.exec(name);
            if (name === ".rodata") this.constants = place;
            else if (variable) this.variables.set(variable[1], place);
        }
    }

    /** The parameters, variables and instructions of a function */
    function(name) {
        this.seen.add(name);
        return this.#functions.get(name);
    }

    /** All functions with their names, for what isn't part of a proof */
    get all() { return [...this.#functions]; }
}

/** Whether an instruction only changes variables, with all that is in it */
function onlyCalculates([name, ...rest]) {
    return (["then", "else", "select", "drop", "local.get", "local.set", "local.tee"].includes(name) || /^[ivf]\d+(x\d+)?\.(?!store)\w+$/.test(name))
        && rest.every(x => !Array.isArray(x) || onlyCalculates(x));
}

/** One run. decisions says where to go at the first branches that depend on the data, path collects their conditions,
 * taken has them in a simple form, and open has what to try later.
 *
 * It also remembers what a proof has to account for: the addresses which got something before the run (given), those
 * which the code has read before it has written there itself (wanted), and those where it has written. A proof can assume
 * something about the inputs: conditions for z3 (assumed), and sums for reals.mjs (assumptions). choose() then returns
 * numbers for some of them.
 *
 * tables has large tables whose content is a function of the index, each with its address, its size and this function.
 *
 * replaced has what to call instead of some functions, for those whose results have nothing to do with what is proven.
 * stored can look at what the code stores: it gets the address and the bytes, and may return others to go on with. If
 * these are unknown, what comes later is proven for any bytes there.
 * If joined is true, both ways of an if that only sets variables are one, as if it was a select. This is for functions
 * with many ways, but then the examples may miss some of them. */
export class Machine {
    path = [];
    taken = [];
    open = [];
    memory = new Map();
    given = new Set();
    wanted = new Set();
    written = new Set();
    margins = new Set();
    leftovers = new Set();
    assumed = [];
    assumptions = [];
    choose = null;
    replaced = {};
    stored = null;
    stackChoices = 0;
    storeLog = null; // optional list of stores, before overlapping writes are combined
    isReal = true;
    joined = false;
    tables = [];
    ways = new Map(); // for each instruction that has decided something, where it has gone
    used = new Set();
    rounds = 0;
    local = null;
    kinds = null;
    returned = null;

    constructor(module, decisions = []) {
        this.module = module;
        this.globals = new Map(module.globals);
        this.decisions = [...decisions];
    }

    unknown(name, bits) {
        return BitVec(name, bits);
    }

    /** A byte that nothing has written yet. Only constants have a known one. */
    untouched(address) {
        if (this.module.constants.has(address)) return this.module.data.get(address) ?? 0; // wasm-opt omits zeros.
        return new Part(this.unknown(`memory ${address}`, 8), 0);
    }

    // What a proof does with the memory, before and after the run

    /** Put inputs there. */
    write(address, values, bits = 8) {
        const size = bits / 8;
        values.forEach((value, i) => split(value, size).forEach((part, k) => this.memory.set(address + i * size + k, part)));
        for (const i of from(address, values.length * size)) this.given.add(i);
    }

    /** Results from there */
    read(address, count, bits = 8) {
        const size = bits / 8;
        return Array.from({ length: count }, (_, i) => term(join(this.bytesAt(address + size * i, size)), bits));
    }

    /** A table of bytes with f(i) at each place i. f takes numbers and terms. If the code only copies bytes from it, a few
     * functions show which ones. */
    table(address, count, f) {
        this.write(address, mapBytes(f, count));
        this.tables.push([address, count, f]);
    }

    /** The code may read there, but nothing may depend on what it finds. */
    margin(address, count) {
        for (const i of from(address, count)) this.margins.add(i);
    }

    /** The code may leave anything there. */
    scratch(address, count) {
        for (const i of from(address, count)) this.leftovers.add(i);
    }

    // What the code does with it

    bytesAt(address, count) {
        return Array.from({ length: count }, (_, i) => {
            let found = this.memory.get(address + i);
            if (found === undefined) this.memory.set(address + i, found = this.untouched(address + i));
            return found;
        });
    }

    /** Where an instruction reads or writes. This sum has more than 32 bits: a large one is outside of the memory. */
    place(address, offset) {
        if (isKnown(address)) return address + offset;
        const known = simplify(address).value;
        return known === null ? ZeroExt(32, address).add(offset) : Number(known) + offset;
    }

    fetch(address, count) {
        if (!isKnown(address)) return this.lookUp(address, count);
        for (const i of from(address, count)) if (!this.written.has(i)) this.wanted.add(i);
        return this.bytesAt(address, count);
    }

    /** The content of a table. Its index depends on the data. */
    lookUp(address, count) {
        let start = 0;
        const index = [], todo = [address];
        while (todo.length) {
            const part = todo.pop();
            if (part.value !== null) start += Number(part.value);
            else if ((part.kind === Op.BADD || part.kind === Op.ZERO_EXT) && fits(part, false)) todo.push(...part.parts);
            else if (part.kind === Op.BSUB && part.parts.length === 2 && part.parts[1].value !== null) {
                // This may not fit, but the solver checks all places below.
                start -= Number(part.parts[1].value);
                todo.push(part.parts[0]);
            }
            else index.push(part);
        }
        const largest = sum(index.map(most));
        for (const [place, size, f] of this.tables) {
            const table = from(place, size);
            if (start === place && count === 1 && largest < size && this.written.isDisjointFrom(table)) {
                for (const i of table) this.wanted.add(i);
                return split(lowest(f(Sum(index.map(part => extended(part, 32)))), 8), 1);
            }
        }
        let bits = (1n << BigInt(bitLength(largest))) - 1n, first = 0n;
        if (index.length === 1) {
            first = alwaysSet(index[0]);
            bits = settable(index[0]) & ~first;
        }
        if (bitCount(bits) > 8) throw new Stuck(`the address depends on the data and can have ${2 ** bitCount(bits)} values`);
        // All combinations of these bits, the largest one first
        const places = [bits];
        while (places.at(-1)) places.push(places.at(-1) - 1n & bits);
        start += Number(first);
        using solver = new Solver("QF_BVFP");
        solver.add(this.condition());
        if (solver.check(...places.map(place => address.ne(start + Number(place)))) !== "unsat") {
            throw new Stuck("the address depends on the data and can have more values than expected");
        }
        let value = null;
        for (const place of places) {
            const at = from(start + Number(place), count);
            // Only ask about places where there is nothing to read.
            if (!this.strange(at).isSubsetOf(this.written) && solver.check(address.eq(at.start)) === "unsat") continue;
            const found = term(join(this.fetch(at.start, count)), 8 * count);
            // If it's none of the others, it's the first one.
            value = value === null ? found : If(index.length === 1 ? index[0].eq(first + place) : address.eq(at.start), found, value);
        }
        // Without any place, nothing can lead here.
        return value === null ? Array(count).fill(0) : split(value, count);
    }

    /** Those which are neither inputs nor constants */
    strange(addresses) {
        return new Set(addresses.keys().filter(i => !this.given.has(i) && !this.margins.has(i) && !this.module.constants.has(i)));
    }

    /** A packed list on the private stack can have its next slot at several addresses.
     * Enumerate the exact choices on this path. Only a final unsat permits the write.
     * Preserve the old byte unless this store actually selects it, even for overlaps. */
    putOnStack(address, parts) {
        using solver = new Solver("QF_BVFP");
        solver.add(this.condition());
        const choices = [];
        for (;;) {
            const answer = solver.check();
            if (answer === "unsat") break;
            if (answer !== "sat" || choices.length >= this.stackChoices) throw new Stuck("could not enumerate all stack destinations");
            const value = solver.value(address)?.value;
            const at = Number(value);
            if (value == null || !Number.isSafeInteger(at) || !this.module.stack.has(at) || !this.module.stack.has(at + parts.length - 1)) {
                throw new Stuck("a computed destination is not entirely on the stack");
            }
            choices.push(at);
            solver.add(address.ne(at));
        }
        this.storeLog?.push({ address, choices, parts });
        for (const at of choices) {
            const selected = address.eq(at), old = this.bytesAt(at, parts.length);
            const bytes = parts.map((part, i) => same(part, old[i]) ? part :
                new Part(If(selected, term(join([part]), 8), term(join([old[i]]), 8)), 0));
            this.putBytes(at, bytes);
        }
    }

    put(address, parts) {
        if (!isKnown(address) && this.stackChoices && !this.stored) return this.putOnStack(address, parts);
        if (!isKnown(address)) throw new Stuck(`the address depends on the data: ${String(address).replace(/\s+/g, " ").slice(0, 1500)}`);
        const others = this.stored?.(address, parts);
        if (others) this.isReal = false;
        this.storeLog?.push({ address: BitVecVal(address, 64), choices: [address], parts: others ?? parts });
        this.putBytes(address, others ?? parts);
    }

    putBytes(address, parts) {
        parts.forEach((part, i) => {
            this.memory.set(address + i, part);
            this.written.add(address + i);
        });
    }

    // Control

    /** What is true for all inputs that lead here. The first part is what a proof assumes, the other one comes from
     * branches. */
    condition() {
        return And(And(this.assumed), ...this.path);
    }

    /** Which of these inputs are zero or the same as an earlier one, for all inputs that lead here: pairs for substitute().
     * reals.mjs doesn't look at branches. So a formula puts these into both sides of what it says. */
    fixed(terms) {
        const inputs = terms.filter(x => x.isVariable), found = [], isSure = claim => {
            using solver = new Solver("QF_BV", 100_000);
            solver.add(...this.path, Not(claim));
            return solver.check() === "unsat";
        };
        for (const [i, x] of this.path.length ? inputs.entries() : []) {
            const others = inputs.slice(0, i).filter(y => y.size === x.size && !found.some(([z]) => z === y));
            const same = [BitVecVal(0, x.size), ...others].find(y => isSure(x.eq(y)));
            if (same) found.push([x, same]);
        }
        return found;
    }

    /** Whether this contradicts what a proof assumes, if that is easy to see */
    excluded(condition) {
        if (!this.assumed.length) return false;
        const assumed = And(this.assumed);
        using solver = new Solver("QF_BVFP", 100_000);
        // If no value of a sum is possible, its parts don't matter.
        solver.add(substitute(And(assumed, condition), sumsIn(assumed).map(x => [x, FreshConst(x.sort)])));
        return solver.check() === "unsat";
    }

    /** Whether an i32 is not zero */
    holds(condition) {
        if (isKnown(condition)) return !!condition;
        condition = truth(condition);
        const known = simplify(condition);
        if (isTrue(known) || isFalse(known)) return isTrue(known);
        const opposite = simplify(Not(condition));
        for (const before of this.taken) if (before === known || before === opposite) return before === known; // the same question again
        if (this.path.length === this.decisions.length) {
            const isPossible = !this.excluded(known);
            // Nothing is lost if both ways are excluded: no input leads here then.
            if (isPossible && !this.excluded(opposite)) this.open.push([...this.decisions, false]);
            this.decisions.push(isPossible);
        }
        const choice = this.decisions[this.path.length];
        this.path.push(choice ? condition : Not(condition));
        this.taken.push(choice ? known : opposite);
        return choice;
    }

    // Remember where an instruction goes.
    went(item, way) {
        if (!this.ways.has(item)) this.ways.set(item, new Set());
        this.ways.get(item).add(way);
        return way;
    }

    call(name, ...values) {
        const body = this.module.function(name), other = this.replaced[name.slice(1)];
        if (other) {
            this.isReal = false;
            const result = other(...values) ?? null;
            return !body || body.some(item => item[0] === "result") ? result : null;
        }
        if (!body) throw new Stuck(`nobody knows what ${name} does`);
        const outer = [this.local, this.kinds];
        [this.local, this.kinds] = [new Map(), new Map()];
        let start = 0;
        for (; start < body.length && ["type", "param", "result", "local", "export"].includes(body[start][0]); start++) {
            const [kind, name, type] = body[start];
            if (kind !== "param" && kind !== "local") continue;
            this.kinds.set(name, type);
            this.local.set(name, kind === "param" ? values.shift() : type === "v128" ? Array(16).fill(0) : type === "i64" ? 0n : 0);
        }
        try {
            return this.block(body.slice(start), null);
        } catch (branch) {
            if (!(branch instanceof Branch) || branch.label !== null) throw branch;
            return branch.value;
        } finally {
            [this.local, this.kinds] = outer;
        }
    }

    // The instructions of a block. A branch to its label ends it.
    block(body, label) {
        let value = null;
        try {
            for (const item of body) value = this.value(item);
        } catch (branch) {
            if (!(branch instanceof Branch) || label === null || branch.label !== label) throw branch;
            value = branch.value;
        }
        return value;
    }

    /** The label and the instructions of a block, loop or if */
    body(item) {
        const label = typeof item[1] === "string" ? item[1] : null;
        let start = label === null ? 1 : 2;
        while (start < item.length && ["result", "type"].includes(item[start][0])) start++;
        return [label, item.slice(start)];
    }

    value(item) {
        const [name, ...rest] = item;
        switch (name) {
        case "local.get":
            return this.local.get(rest[0]);
        case "local.set":
        case "local.tee": {
            const value = this.value(rest[1]);
            this.local.set(rest[0], value);
            return value;
        }
        case "global.get":
            return this.globals.get(rest[0]);
        case "global.set":
            this.globals.set(rest[0], this.value(rest[1]));
            return null;
        case "block": {
            const [label, body] = this.body(item);
            return this.block(body, label);
        }
        case "loop": {
            const [label, body] = this.body(item);
            for (;;) {
                if (++this.rounds > MOST_ROUNDS) throw new Stuck("a loop has no end");
                try {
                    return this.block(body, null);
                } catch (branch) {
                    if (!(branch instanceof Branch) || label === null || branch.label !== label) throw branch;
                }
            }
        }
        case "if": {
            const [label, [test, then, otherwise = ["else"]]] = this.body(item), condition = this.value(test);
            if (this.joined && decided(condition) === null && onlyCalculates(then) && onlyCalculates(otherwise)) return this.joinWays(condition, [then, otherwise], item);
            const way = this.went(item, this.holds(condition)) ? then : otherwise;
            return this.block(way.slice(1), label);
        }
        case "br":
            throw new Branch(rest[0], rest.length > 1 ? this.value(rest[1]) : null);
        case "br_if": {
            const value = rest.length > 2 ? this.value(rest[1]) : null;
            if (this.went(item, this.holds(this.value(rest.at(-1))))) throw new Branch(rest[0], value);
            return value;
        }
        case "br_table": {
            const labels = rest.filter(x => typeof x === "string"), index = this.value(rest.at(-1)), last = labels.length - 1;
            let i = isKnown(index) ? Math.min(index, last) : 0;
            // Go through all ways, one after the other, if this depends on the data.
            while (!isKnown(index) && i < last && !this.holds(flag(index.eq(i), 32))) i++;
            throw new Branch(this.went(item, labels[i]));
        }
        case "return":
            throw new Branch(null, rest.length ? this.value(rest[0]) : null);
        case "call":
            return this.call(rest[0], ...rest.slice(1).map(x => this.value(x)));
        case "call_indirect": {
            const values = rest.filter(x => Array.isArray(x) && x[0] !== "type").map(x => this.value(x)), index = values.pop();
            if (!isKnown(index) || !this.module.table.has(index)) throw new Stuck("nobody knows which function a pointer means");
            return this.call(this.module.table.get(index), ...values);
        }
        case "drop":
            this.value(rest[0]);
            return null;
        case "select": {
            const [yes, no, condition] = rest.slice(-3).map(x => this.value(x));
            return this.selected(yes, no, condition, this.kindOf(item));
        }
        case "memory.copy": {
            const [to, start, count] = rest.map(x => this.value(x));
            this.put(to, this.fetch(start, count));
            return null;
        }
        case "memory.fill": {
            const [to, value, count] = rest.map(x => this.value(x));
            this.put(to, Array(count).fill(split(value, 1)[0]));
            return null;
        }
        case "nop":
            return null;
        case "unreachable":
            throw new Stuck("it goes to a place where the program stops");
        default:
            return this.compute(name, rest);
        }
    }

    /** The type of the value of an instruction */
    kindOf([name, ...rest]) {
        if (name === "local.get" || name === "local.tee") return this.kinds.get(rest[0]);
        if (name === "select") return this.kindOf(rest[0][0] === "result" ? rest[1] : rest[0]);
        if (!name.includes(".")) return (name === "call" ? this.module.function(rest[0]) : rest).find(x => x[0] === "result")[1];
        const [shape, operation] = name.split("."), isVector = shape.includes("x");
        if (!isVector && (COMPARE[operation] || COMPARE_FLOATS[operation]) || ["eqz", "any_true", "all_true", "bitmask"].includes(operation)) return "i32";
        if (operation.startsWith("extract_lane")) return { i8x16: "i32", i16x8: "i32" }[shape] ?? shape.slice(0, 3);
        return isVector ? "v128" : shape;
    }

    /** One of two values of this type. Without a branch, there are fewer ways. */
    selected(yes, no, condition, kind) {
        const choice = isKnown(yes) && yes === no ? true : decided(condition);
        if (choice !== null) return choice ? yes : no;
        condition = truth(condition);
        const choose = (a, b, bits) => If(condition, term(a, bits), term(b, bits));
        if (Array.isArray(yes)) return yes.map((a, i) => same(a, no[i]) ? a : new Part(choose(join([a]), join([no[i]]), 8), 0));
        const bits = Number(kind.slice(1));
        // The smaller one of a sum and its largest value is the sum.
        const different = term(yes, bits).ne(term(no, bits));
        if (this.excluded(And(Not(condition), different))) return yes;
        if (this.excluded(And(condition, different))) return no;
        const chosen = choose(yes, no, bits);
        if (kind === "f32" && [yes, no].every(x => isKnown(x) || REALS.has(x))) REALS.set(chosen, If(condition, real(yes), real(no)));
        return chosen;
    }

    /** What an if leaves in variables, and its own value if it has one */
    joinWays(condition, ways, item) {
        const before = this.local;
        const [[yes, then], [no, otherwise]] = ways.map(way => {
            this.local = new Map(before);
            return [this.block(way.slice(1), null), this.local];
        });
        this.local = new Map([...then].map(([name, x]) => [name, x === otherwise.get(name) ? x : this.selected(x, otherwise.get(name), condition, this.kinds.get(name))]));
        this.went(item, true);
        this.went(item, false);
        return item.some(x => Array.isArray(x) && x[0] === "result") ? this.selected(yes, no, condition, this.kindOf(item)) : null;
    }

    // Numbers and vectors

    compute(name, rest) {
        const [shape, operation] = name.split(".");
        this.used.add(name);
        const plain = rest.filter(x => typeof x === "string");
        const bits = Number(/^[ivf](\d+)/.exec(name === "v128.const" ? plain[0] : shape)[1]);
        if (name === "f32.const") return floatNumber(plain[0]);
        if (operation === "const") {
            const values = (shape === "v128" ? plain.slice(1) : plain).map(x => known(BigInt.asUintN(bits, big(x)), bits));
            return shape === "v128" ? values.flatMap(value => split(value, bits / 8)) : values[0];
        }
        const offset = plain.filter(x => x.startsWith("offset=")).reduce((total, x) => total + number(x.slice(7)), 0);
        const lane = plain.filter(x => !x.includes("=")).map(number);
        const values = rest.filter(x => Array.isArray(x)).map(x => this.value(x));
        if (operation.includes("load")) return this.load(shape, bits, operation, this.place(values[0], offset), values[1], lane);
        if (operation.includes("store")) return this.store(shape, bits, operation, this.place(values[0], offset), values[1], lane);
        if (shape === "v128") return operation === "any_true" ? applied(x => flag(x.ne(0), 32), 128, join(values[0])) : this.bitwise(operation, values);
        if (shape.includes("x")) return this.simd(bits, operation, values, lane, shape);
        if (shape === "f32" && operation === "reinterpret_i32") return values[0];
        if (shape === "f32" && operation === "abs") {
            const magnitude = applied(x => x.and(0x7fffffff), 32, values[0]);
            if (!isKnown(magnitude) && REALS.has(values[0])) REALS.set(magnitude, fpAbs(real(values[0])));
            return magnitude;
        }
        if (shape === "f32") return calculate(operation, values, false);
        if (operation.startsWith("trunc_sat_f32")) return truncated(values[0], operation.endsWith("s"));
        if (operation === "reinterpret_f32") return values[0];
        if (BITWISE[operation]) return join(this.bitwise(operation, values.map(value => split(value, bits / 8))));
        if (operation === "wrap_i64") return applied(x => lowest(x, 32), 64, ...values);
        if (operation.startsWith("extend")) {
            const size = Number(/\d+/.exec(operation)[0]), signed = operation.endsWith("s");
            return applied(x => extended(lowest(x, size), bits, signed), operation.slice(6, 8) === "_i" ? 32 : bits, ...values);
        }
        if (SHIFT[operation] && isKnown(values[1])) return join(this.shifted(operation, split(values[0], bits / 8), Number(BigInt(values[1]) % BigInt(bits))));
        // The lowest number divided by -1 has no result.
        if (DIVISION[operation] && (!isKnown(values[1]) || !values[1] || BigInt.asIntN(bits, BigInt(values[1])) === -1n)) throw new Stuck("nobody knows that this division has a result");
        return applied(NUMBERS[operation], bits, ...values);
    }

    load(shape, bits, operation, address, vector, lane) {
        const [, sizeText, countText, kind] = /^load(\d*)(?:x(\d))?_?(\w*)/.exec(operation), size = Number(sizeText || bits), count = Number(countText ?? 1);
        const parts = this.fetch(address, size * count / 8);
        if (shape !== "v128") return size < bits ? applied(x => extended(x, bits, kind === "s"), size, join(parts)) : join(parts);
        if (count > 1) {
            const each = Array.from({ length: count }, (_, i) => join(parts.slice(i * size / 8, (i + 1) * size / 8)));
            return each.flatMap(value => split(applied(x => extended(x, 2 * size, kind === "s"), size, value), size / 4));
        }
        if (kind === "splat") return Array(bits / size).fill(parts).flat();
        if (kind === "lane") return vector.toSpliced(lane[0] * size / 8, parts.length, ...parts);
        return [...parts, ...Array(16 - parts.length).fill(0)];
    }

    store(shape, bits, operation, address, value, lane) {
        const size = Number(/^store(\d*)/.exec(operation)[1] || bits), start = lane.length ? lane[0] * size / 8 : 0;
        const parts = shape === "v128" ? value : split(value, bits / 8);
        this.put(address, parts.slice(start, start + size / 8));
        return null;
    }

    simd(bits, name, values, lane, shape) {
        const [a, b] = values, size = bits / 8, half = bits / 2, signed = name.endsWith("s");
        if (shape === "f32x4" && !/^(splat|extract|replace)/.test(name)) {
            const all = values.map(value => lanes(value, 32));
            return all[0].flatMap((_, i) => split(calculate(name, all.map(value => value[i]), true), 4));
        }
        if (name.startsWith("trunc_sat_f32")) return lanes(a, 32).flatMap(value => split(truncated(value, signed), 4));
        if (name === "relaxed_trunc_f32x4_s") return lanes(a, 32).flatMap(value => split(relaxedTruncated(value), 4));
        if (name === "shuffle") return lane.map(i => i < 16 ? a[i] : b[i - 16]);
        if (name === "swizzle") return b.map(i => isKnown(i) ? i < 16 ? a[i] : 0 : new Part(this.chosen(a, join([i])), 0));
        if (name === "relaxed_swizzle") return b.map(i => isKnown(i) ? i < 16 ? a[i] : i > 127 ? 0 : new Part(free(8), 0) : new Part(this.relaxedByte(a, join([i])), 0));
        if (RELAXED[name]) return each(RELAXED[name], bits, values);
        if (name === "splat") return Array(16 / size).fill(split(a, size)).flat();
        if (name === "all_true") return applied((...x) => flag(And(x.map(value => value.ne(0))), 32), bits, ...lanes(a, bits));
        if (name === "bitmask") {
            const top = 1n << BigInt(bits - 1);
            const highest = lanes(a, bits).reverse().map(lane => {
                const x = term(lane, bits);
                return most(x) < top ? BitVecVal(0, 1) : alwaysSet(x) & top ? BitVecVal(1, 1) : Extract(bits - 1, bits - 1, x);
            });
            const found = Concat(highest);
            return highest.every(x => x.value !== null) ? Number(simplify(found).value) : ZeroExt(32 - highest.length, found);
        }
        if (name.startsWith("extract_lane")) {
            const value = lanes(a, bits)[lane[0]];
            return bits < 32 ? applied(x => extended(x, 32, signed), bits, value) : value;
        }
        if (name === "replace_lane") return a.toSpliced(lane[0] * size, size, ...split(b, size));
        if (SHIFT[name]) {
            if (!isKnown(b)) throw new Stuck("the size of a shift depends on the data");
            return Array.from({ length: 16 / size }, (_, i) => this.shifted(name, a.slice(size * i, size * i + size), b % bits)).flat();
        }
        if (name.startsWith("narrow")) return values.flatMap(value => each(x => clamp(x, bits, signed), 2 * bits, [value], bits));
        if (/^(extend|extmul|extadd|dot)/.test(name)) {
            let both = values.map(value => each(x => extended(x, bits, signed), half, [value], bits));
            if (/_(low|high)_/.test(name)) {
                both = both.map(value => name.includes("_low_") ? value.slice(0, 16) : value.slice(16));
                return name.startsWith("extend") ? both[0] : each(multiply, bits, both);
            }
            if (name.startsWith("dot")) both = [[0, 16].flatMap(i => each(multiply, bits, both.map(value => value.slice(i, i + 16))))];
            const sums = Array.from({ length: 32 / size }, (_, i) => join(both[0].slice(size * i, size * i + size)));
            return Array.from({ length: 16 / size }, (_, i) => split(applied(add, bits, sums[2 * i], sums[2 * i + 1]), size)).flat();
        }
        return each(LANES[name], bits, values);
    }

    /** One of 16 bytes, or zero if the index is larger */
    chosen(parts, index) {
        const possible = settable(index);
        return parts.reduce((value, part, i) => BigInt(i) & ~possible ? value : If(index.eq(i), term(join([part]), 8), value), BitVecVal(0, 8));
    }

    /** The same, but numbers from 16 to 127 can give zero or another byte */
    relaxedByte(parts, index) {
        if (!(settable(index) & 0x70n)) return this.chosen(parts, index);
        return where(Or(ULT(index, 16), index.lt(0)), this.chosen(parts, index));
    }

    /** One lane. If it has several terms, or one that remains as a whole, a shift by whole bytes moves them. */
    shifted(name, parts, count) {
        if (count % 8 === 0) {
            const kept = name === "shl" ? parts.slice(0, parts.length - count / 8) : parts.slice(count / 8);
            const isWhole = () => {
                const whole = join(kept);
                return isTerm(whole) && whole.kind !== Op.EXTRACT;
            };
            if (isKnown(parts[0]) || runOf(parts) < parts.length || isWhole()) {
                if (name === "shr_s") return count ? split(applied(x => extended(x, 8 * parts.length, true), 8 * kept.length, join(kept)), parts.length) : parts;
                const zeros = Array(count / 8).fill(0);
                return name === "shl" ? [...zeros, ...kept] : [...kept, ...zeros];
            }
        }
        return split(applied(x => SHIFT[name](x, BitVecVal(count, x.size)), 8 * parts.length, join(parts)), parts.length);
    }

    /** Byte by byte. Those that are kept or cleared stay what they are. */
    bitwise(name, values) {
        const result = [];
        while (result.length < values[0].length) {
            const rest = values.map(value => value.slice(result.length)), either = name === "or" || name === "xor";
            if ((name === "and" || either) && conditionOf(rest[1][0]) === null && (isKnown(rest[0][0]) || conditionOf(rest[0][0]) !== null)) rest.reverse();
            const parts = rest.map(value => value[0]), choice = parts.at(-1), condition = conditionOf(choice);
            if (name === "and" && parts.includes(0) || name === "andnot" && choice === 255) result.push(0);
            else if (name === "or" && parts.includes(255)) result.push(255);
            else if (name === "and" && parts.includes(255)) result.push(parts[parts[0] === 255 ? 1 : 0]);
            else if (either && parts.includes(0)) result.push(parts[parts[0] === 0 ? 1 : 0]);
            else if (name === "bitselect" && (choice === 0 || choice === 255 || same(parts[0], parts[1]))) result.push(parts[choice === 0 ? 1 : 0]);
            else if (condition !== null && ["bitselect", "and", "andnot"].includes(name)) {
                const pair = name === "and" ? [parts[0], 0] : name === "andnot" ? [0, parts[0]] : parts.slice(0, 2);
                const [yes, no] = pair.map(part => term(join([part]), 8));
                result.push(new Part(If(condition, yes, no), 0));
            } else {
                const count = commonRun(rest);
                result.push(...split(applied(BITWISE[name], 8 * count, ...rest.map(value => join(value.slice(0, count)))), count));
            }
        }
        return result;
    }
}

/** All ways through a function: prepare(machine) fills the memory and returns the arguments. Yields each machine after
 * its run. */
export function* run(module, name, prepare, make = decisions => new Machine(module, decisions)) {
    const todo = [[]];
    while (todo.length) {
        const machine = make(todo.pop()), values = prepare(machine);
        machine.returned = machine.call(`$${name}`, ...values);
        todo.push(...machine.open);
        yield machine;
    }
}
