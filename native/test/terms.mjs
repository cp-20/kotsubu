// Check how symbolic.mjs rewrites terms, before prove.mjs relies on it.
//
// Each rule gets random terms, which are often too large for their size. z3 has to prove that its result is what the plain
// definition says. The definition uses nothing of symbolic.mjs. mistakes() has rewrites which are wrong: z3 has to find a
// difference, and the rules must not make them.
//
// This also checks what reals.mjs says about terms, with random numbers.
import { Fraction } from "./fraction.mjs";
import { answers } from "./pool.mjs";
import * as random from "./random.mjs";
import { Meaning, Unclear, floatValue } from "./reals.mjs";
import {
    FLOATS, Machine, Module, Stuck, absolute, add, alwaysSet, clamp, exactMost, exactSpan, extended, fits, flag, higher, join, keepLimits, least, lower, lowest, most, multiply,
    oneOf, run, settable, smallerOf, span, split, subtract, term as termOf, truth,
} from "./symbolic.mjs";
import {
    And, BitVec, BitVecVal, BoolVal, Concat, Extract, FPVal, If, LShR, Op, Product, RNE, RotateLeft, SRem, SignExt, Solver, Sum, UDiv, ULE, ULT, ZeroExt, fpSignedToFP, isTrue,
    simplify, substitute,
} from "./z3.mjs";

const VARIABLES = [4, 7, 8, 8].map((bits, i) => BitVec(`v${i}`, bits));
const many = (count, f) => Array.from({ length: count }, (_, i) => f(i));

function stop(reason) {
    console.error(reason);
    process.exit(1);
}

function widened(term, bits) {
    const grow = bits - term.size;
    return grow < 0 ? Extract(bits - 1, 0, term) : grow ? random.one([SignExt, ZeroExt])(grow, term) : term;
}

/** A random term with this size */
function anything(bits, depth) {
    if (!depth || random.often(10)) {
        if (random.often(30)) return BitVecVal(random.one([0n, 1n, 3n, 60n, 127n, 128n, 255n, -1n, -128n, random.bits(bits)]), bits);
        return widened(random.one(VARIABLES), bits);
    }
    const one = (size = bits) => anything(size, depth - 1), kind = random.some(19);
    if (kind === 0) return one().sub(one());
    if (kind === 1 && bits > 8) return Concat(one(bits - 8), one(8));
    if (kind === 2) return If(one(8).lt(one(8)), one(), one());
    if (kind === 3) return one().shr(random.some(bits));
    if (kind === 4) return LShR(one(), random.some(bits));
    if (kind === 5 && bits < 32) {
        const low = random.one([0, 0, 8, 3]);
        return Extract(low + bits - 1, low, one(bits + 16));
    }
    if (kind === 6 && bits > 8) return widened(one(random.one([8, bits - 8, 7])), bits);
    if (kind === 7) return one().mul(one());
    if (kind === 8) return Sum(one(), one(), one());
    if (kind === 9) return one().mul(one()).mul(one());
    // One node with more than two parts, for example
    if (kind === 10) return simplify(random.one([(x, y, z) => x.add(y).add(z), (x, y, z) => x.mul(y).mul(z), (x, y, z) => x.mul(y).sub(z)])(one(), one(), one()));
    if (kind === 14) return random.one([UDiv, (x, y) => x.div(y)])(one(), BitVecVal(random.one([1, 3, 16, 100, 0, -5]), bits));
    // There are no rules for these.
    if (kind === 11) return random.one([(x, y) => x.and(y), (x, y) => x.or(y), (x, y) => x.xor(y)])(one(), one());
    if (kind === 12) return random.one([x => x.not(), x => x.neg(), x => x.shl(random.some(bits)), x => x.shl(one()), x => RotateLeft(x, 3), x => SRem(x, 5)])(one());
    if (kind === 13) {
        // reals.mjs knows some of these.
        const x = one(), half = BitVecVal(1n << BigInt(bits - 1), bits), whole = random.one(VARIABLES);
        return random.one([
            () => x.xor(half),
            () => bits > 8 ? Concat(Extract(bits - 1, 8, x).xor(1n << BigInt(bits - 9)), Extract(7, 0, x)) : x.xor(half),
            () => If(x.eq(0), 0, x),
            () => If(x.ne(0), x, 0),
            () => bits > 8 ? If(whole.eq(0), 0, ZeroExt(bits - whole.size, whole)) : x,
            () => widened(whole, bits).mul(widened(random.one(VARIABLES), bits)),
            () => x.mul(x),
            () => widened(clamp(x, bits / 2, random.often(50)), bits),
            () => If(x.gt(20), 20, x),
            () => If(BitVecVal(-5, bits).lt(x), x, -5),
            () => If(x.lt(3), x, 3),
            () => If(x.lt(3), BitVecVal(random.one([0, 1, -1]), bits), 0),
        ])();
    }
    return one().add(one());
}

/** A random float, calculated from numbers with a few bits */
function anyFloat(depth) {
    if (!depth) return fpSignedToFP(RNE(), widened(anything(16, 2), 32));
    const { mul, add, sub, pmin, pmax } = FLOATS, constant = FPVal(random.one([1 / 255, 255, 1.5, 0.1, -3, 1 / 1020, random.real(-9, 9)])), x = anyFloat(depth - 1);
    const sample = () => pmin(FPVal(255), pmax(FPVal(0), x));
    return random.one([
        () => mul(x, constant), () => mul(constant, x), () => add(x, constant), () => add(x, anyFloat(depth - 1)), () => sub(x, anyFloat(depth - 1)),
        () => pmin(constant, x), () => pmax(constant, x), () => pmin(x, constant), sample, () => add(sample(), FPVal(3 * 2 ** 22)),
    ])();
}

/** Two numbers in order */
const ends = (low, high) => many(2, () => low + random.some(high - low)).sort((a, b) => a - b);

/** A random number that is limited several times, and changed after each time */
function limits(count) {
    let x = SignExt(8, VARIABLES[3]);
    for (let i = 0; i < count; i++) {
        const [low, high] = ends(-150, 150);
        x = random.one([If(x.lt(low), low, x), If(x.gt(high), high, x), If(x.lt(low), low, If(x.gt(high), high, x))]).mul(random.one([1, 1, 2, -1])).add(random.some(198) - 99);
    }
    return x;
}

function limited(value, bits, signed) {
    const [low, high] = signed ? [-(2 ** (bits - 1)), 2 ** (bits - 1) - 1] : [0, 2 ** bits - 1];
    return Extract(bits - 1, 0, If(value.lt(low), low, If(value.gt(high), high, value)));
}

/** What the rules say about the range of a result, which has to be true for the plain one */
function* ranges(name, result, plain) {
    const [low, high] = span(result), number = value => BitVecVal(value, result.size);
    yield [name, And(plain.ge(low), plain.le(high), ULE(number(least(result)), plain), ULE(plain, number(most(result)))), BoolVal(true)];
    yield [name, plain.and(number(settable(result)).not()).eq(0), BoolVal(true)];
}

/** The limits of numbers that are far away from each other, and of those that are always at one of them, or almost. Random
 * terms rarely have these. */
function checkLimits() {
    for (const signed of [false, true]) {
        const x = VARIABLES[2], byte = (signed ? SignExt : ZeroExt)(8, x);
        for (const [value, isNumber] of [[If(x.eq(0), BitVecVal(-5, 16), BitVecVal(100, 16)), false],
            [byte.add(-255), true], [byte.add(-254), false], [byte.add(254), false], [byte.add(255), true]]) {
            const found = clamp(value, 8, signed), plain = limited(value, 8, signed);
            for (const [, result, expected] of [["", found, plain], ...ranges("", found, plain)]) {
                if (answerTo(result.ne(expected)) !== "unsat") stop(`The rules are wrong about ${value} within its limits: ${result}`);
            }
            if (found.value === null === isNumber) stop(`${value} is ${isNumber ? "always" : "not always"} at one of its limits, but the rules say ${found}`);
        }
    }
}

/** What the rules make of a term, and what that has to be */
function* claims(term) {
    const { size, kind, parts } = term, extend = (signed, bits, x) => (signed ? SignExt : ZeroExt)(bits - x.size, x), yes = BoolVal(true);
    for (const bits of new Set([2 * size, 32])) if (bits !== size) for (const signed of [false, true]) yield ["extended", extended(term, bits, signed), extend(signed, bits, term)];
    if (size > 8) {
        yield ["lowest", lowest(term, 8), Extract(7, 0, term)];
        for (const signed of [false, true]) {
            const result = clamp(term, size / 2, signed), plain = limited(term, size / 2, signed);
            yield ["clamp", result, plain];
            yield ["clamp", extended(result, size, signed), extend(signed, size, plain)];
            yield ["clamp", extended(result, size, !signed), extend(!signed, size, plain)];
            yield* ranges("clamp", result, plain);
        }
        const bytes = split(term, size / 8);
        yield ["split", Concat(bytes.map(part => termOf(join([part]), 8)).reverse()), term];
        for (const [first, last] of [[0, size / 8], [1, size / 8], [0, 1], [size >> 4, size / 8]]) {
            yield ["join", termOf(join(bytes.slice(first, last)), 8 * (last - first)), Extract(8 * last - 1, 8 * first, term)];
        }
        // Zeros above it
        yield ["join", termOf(join([bytes[0], ...Array(size / 8 - 1).fill(0)]), size), ZeroExt(size - 8, Extract(7, 0, term))];
    }
    const [low, high] = span(term);
    yield ["span", And(term.ge(low), term.le(high)), yes];
    yield ["most", ULE(term, most(term)), yes];
    yield ["least", ULE(BitVecVal(least(term), size), term), yes];
    yield ["settable", term.and(BitVecVal(settable(term), size).not()).eq(0), yes];
    yield ["alwaysSet", term.and(alwaysSet(term)).eq(alwaysSet(term)), yes];
    // The exact result, calculated with more bits
    const more = 5 * size, operation = { [Op.BADD]: (a, b) => a.add(b), [Op.BMUL]: (a, b) => a.mul(b), [Op.BSUB]: (a, b) => a.sub(b) }[kind];
    if (kind === Op.BSHL && parts[1].value !== null && parts[1].value <= size) yield ["exactMost", ULE(ZeroExt(size, parts[0]).mul(1n << parts[1].value), exactMost(term)), yes];
    if (operation && parts.length <= 4) {
        for (const signed of [true, false]) {
            const result = parts.map(part => extend(signed, more, part)).reduce(operation);
            if (signed) yield ["exactSpan", And(result.ge(exactSpan(term)[0]), result.le(exactSpan(term)[1])), yes];
            else if (exactMost(term) !== null) yield ["exactMost", ULE(result, exactMost(term)), yes];
            if (fits(term, signed)) yield ["fits", result, extend(signed, more, term)];
        }
    }
    for (const value of [0, 1, 5]) {
        yield ["add", add(term, BitVecVal(value, size)), term.add(value)];
        yield ["multiply", multiply(BitVecVal(value, size), term), term.mul(value)];
    }
    const other = widened(VARIABLES[2], size), sign = term.shr(size - 1);
    yield ["subtract", subtract(other.xor(sign), sign), other.xor(sign).sub(sign)];
    yield ["subtract", subtract(term, other), term.sub(other)];
    yield ["truth", truth(term), term.ne(0)];
    // These know the range of their results.
    const smaller = If(term.lt(other), term, other), larger = If(term.gt(other), term, other);
    for (const [name, result, plain] of [["absolute", absolute(term), If(term.lt(0), term.neg(), term)], ["oneOf", oneOf(smaller, lower, term, other), smaller],
        ["oneOf", oneOf(larger, higher, term, other), larger], ["smallerOf", smallerOf(term, other), If(ULT(term, other), term, other)]]) {
        yield [name, result, plain];
        yield* ranges(name, result, plain);
    }
}

/** Terms, and wrong extensions of them with a sign. The first ones are what former versions of extended() have made of
 * them. */
function mistakes() {
    const [x, y, z] = ["x", "y", "z"].map(name => BitVec(name, 8)), [u, v] = ["u", "v"].map(name => ZeroExt(1, BitVec(name, 7)));
    const wide = x => SignExt(8, x), large = BitVec("large", 16);
    return [[Extract(7, 0, large), large], [u.add(v), wide(u).add(wide(v))], ...[x => x, x => simplify(x)].flatMap(shape => [
        [shape(x.mul(y).mul(z)), Product([x, y, z].map(wide))],
        [shape(x.add(y).add(z)), Sum([x, y, z].map(wide))],
        [shape(x.mul(y)), wide(x).mul(wide(y))],
        [shape(x.mul(y).add(z)), wide(x).mul(wide(y)).add(wide(z))],
        [shape(x.sub(y)), wide(x).sub(wide(y))],
        [shape(LShR(x, 1).mul(2).add(y)), LShR(wide(x), 1).mul(2).add(wide(y))],
    ])];
}

function answerTo(condition) {
    using solver = new Solver("QF_BV");
    solver.add(condition);
    return solver.check();
}

function checkMistakes() {
    const all = mistakes();
    for (const [term, wrong] of all) {
        const right = SignExt(8, term), found = extended(term, 16, true);
        if (answerTo(right.ne(wrong)) !== "sat") stop(`z3 believes that ${wrong} is an extension of ${term}`);
        if (answerTo(right.ne(found)) !== "unsat") stop(`The extension of ${term} is not ${found}`);
    }
    console.log(`${all.length} wrong extensions are refused.`);
}

const newMachine = () => new Machine(new Module("(module)"));

/** What symbolic.mjs finds at an unknown address is what is there, for all indexes. */
function checkTables() {
    const [x, y] = VARIABLES.slice(2).map(small => ZeroExt(24, small)), entries = many(1024, i => BitVec(`entry${i}`, 8)), start = 1000;
    const look = (machine, index, size) => {
        try {
            return machine.lookUp(machine.place(index, start), size);
        } catch (reason) {
            if (reason instanceof Stuck) return null;
            throw reason;
        }
    };
    let count = 0;
    // An index, how many bytes are read, what is known about it, and how many bytes the table needs
    for (const [index, size, assumed, needed] of [
        [x, 1, [], 256], [x.shl(2), 4, [], 1024], [x.and(60), 8, [], 68], [x.and(60).or(3), 1, [], 64], [x.add(7), 1, [], 263],
        [x.and(7).mul(4).add(y.and(1)), 2, [], 31], [x, 1, [ULT(x, 20)], 20], [x.shl(2), 4, [x.eq(7)], 32], [x.and(60), 4, [ULT(x, 60)], 60]]) {
        for (const given of [needed, needed - 1]) {
            const machine = newMachine();
            machine.write(start, entries.slice(0, given));
            machine.assumed = assumed;
            const found = look(machine, index, size), isLeft = machine.strange(machine.wanted).size > 0;
            if (!found) stop(`nobody knows what the table has at ${index}`);
            if (given < needed && !isLeft) stop(`nobody notices that the table for ${index} is too small`);
            if (given < needed) continue;
            if (isLeft) stop(`the table for ${index} is large enough`);
            const result = Concat(BitVecVal(0, 8), ...found.map(part => termOf(join([part]), 8))), condition = And(assumed);
            for (let number = 0; number < 512; number++) {
                const values = [[VARIABLES[2], number >> 1], [VARIABLES[3], number & 1]].map(([x, value]) => [x, BitVecVal(value, 8)]);
                const [here, at, bytes] = [condition, index, result].map(x => simplify(substitute(x, values)));
                if (isTrue(here) && bytes !== simplify(Concat(BitVecVal(0, 8), ...entries.slice(Number(at.value)).slice(0, size)))) stop(`wrong numbers from the table for ${index} with ${values}`);
            }
            count++;
        }
    }
    for (const index of [x.mul(y), x.shl(5).add(y), x.shl(9)]) {
        const machine = newMachine();
        machine.write(start, entries);
        if (look(machine, index, 1) && !machine.strange(machine.wanted).size) stop(`the table for ${index} should be too small`);
    }
    console.log(`${count} kinds of tables give what is in them.`);
}

/** Nobody follows a way that the assumptions of a proof exclude, so it doesn't matter if it is stuck. */
function checkWays() {
    const module = new Module(`(module (type $0 (func)) (func $f (param $0 i32) (result i32)
        (if (i32.eq (local.get $0) (i32.const 5)) (then (return (i32.load (i32.mul (local.get $0) (local.get $0))))))
        (i32.const 1)))`);
    const waysIf = (...assumed) => {
        const prepare = machine => {
            const x = BitVec("x", 32);
            machine.assumed = assumed.map(limit => ULT(x, limit));
            return [x];
        };
        try {
            return [...run(module, "f", prepare)].length;
        } catch (reason) {
            return /the address depends on the data/.test(reason.message) ? null : reason.stack;
        }
    };
    for (const [found, expected] of [[waysIf(), null], [waysIf(6), null], [waysIf(5), 1]]) if (found !== expected) stop(`${found} instead of ${expected} ways end`);
    console.log("Only ways that an input leads to are followed.");
}

/** A select is only one of its two values if what a proof assumes decides it, or if there is no difference. It's no problem
 * if that is about long sums. */
function checkChoices() {
    const [x, yes, no] = ["x", "yes", "no"].map(name => BitVec(name, 32)), most = BitVecVal(100, 32);
    const long = Sum(many(10, i => ZeroExt(17, BitVec(`w${i}`, 15)))), small = x => [x.ge(1), x.le(most)];
    for (const [a, b, condition, assumed, one] of [
        [yes, no, x.gt(most), small(x), no], [yes, no, x.ge(1), small(x), yes], [yes, no, x.ne(0), small(x), yes],
        [yes, no, x.gt(99), small(x), null], [yes, no, x.ne(5), small(x), null], [yes, no, x.gt(most), [], null],
        [x, most, most.gt(x), small(x), x], [most, x, most.le(x), small(x), x], [x, most, most.gt(x), [x.le(101)], null],
        [long, most, most.gt(long), small(long), long], [long, most, most.gt(long), [long.le(101)], null]]) {
        const machine = newMachine();
        machine.assumed = assumed;
        const found = machine.selected(a, b, flag(condition, 32), "i32");
        if (one === null ? found === a || found === b : found !== one) stop(`${condition} chooses ${found} if ${assumed}`);
        if (answerTo(And(...assumed, found.ne(If(condition, a, b)))) !== "unsat") stop(`${found} is not what ${condition} chooses`);
    }
}

/** What a rule makes of a term is not the same. */
class Wrong extends Error {}

/** Whether numbers are where reals.mjs expects them. Some are not clear. Unknown numbers for inputs have a value, so only
 * errors remain. */
function* meant(term) {
    const meanings = new Meaning();
    for (const signed of term.size ? [false, true] : [null]) {
        let found;
        try {
            found = signed === null ? meanings.number(term) : meanings.of(term, signed);
        } catch (reason) {
            if (reason instanceof Unclear) continue;
            throw reason;
        }
        let isExact = true, isVague = false;
        for (let i = 0; i < 4; i++) {
            const values = VARIABLES.map(x => [x, BitVecVal(random.one([0n, -1n, 1n << BigInt(x.size - 1), random.bits(x.size)]), x.size)]);
            const result = simplify(substitute(term, values)), actual = signed === null ? floatValue(result) : Fraction.of(signed ? result.signed : result.value);
            const inputs = new Map();
            for (const [x, value] of values) {
                for (const [sums, number] of [[meanings.sums.unsigned, value.value], [meanings.sums.signed, value.signed]]) {
                    if (!sums.has(x)) continue;
                    const { start, parts } = sums.get(x), [[name, factor]] = parts;
                    inputs.set(name, Fraction.of(number).sub(start).div(factor));
                }
            }
            let low = found.start, high = found.start;
            for (const [name, factor] of found.parts) {
                const own = name.split(","), isGiven = own.every(name => inputs.has(name));
                const part = isGiven ? own.reduce((product, name) => product.mul(inputs.get(name)), factor) : Fraction.of(0), rest = isGiven ? 0 : factor.abs();
                [low, high] = [low.add(part).sub(rest), high.add(part).add(rest)];
            }
            if (found.cut) [low, high] = [low, high].map(x => Fraction.max(Fraction.min(x, found.cut[1]), found.cut[0]));
            const [least, largest] = found.range();
            if (low.gt(actual) || high.lt(actual) || least.gt(actual) || largest.lt(actual)) {
                throw new Wrong(`${term} is ${actual.toNumber()} for ${values}, but reals.mjs says ${low.toNumber()} to ${high.toNumber()}, and ${least.toNumber()} to ${largest.toNumber()}`);
            }
            isExact = low.eq(high);
            isVague = signed !== null && high.sub(low).ge(1n << BigInt(term.size - 2));
        }
        yield signed === null ? "float" : isExact ? "exact meaning" : isVague ? "vague meaning" : "meaning";
    }
}

function checked(count) {
    const term = anything(random.one([8, 16, 16, 24]), random.one([1, 2, 2, 3]));
    for (const [name, result, plain] of claims(term)) {
        using solver = new Solver("QF_BV", 300_000);
        solver.add(result.ne(plain));
        const answer = solver.check();
        if (answer === "sat") throw new Wrong(`${name} is wrong for ${term} with ${VARIABLES.map(x => `${x} = ${solver.value(x)}`)}: ${result}`);
        count(answer === "unknown" ? "too hard" : name);
    }
    for (const name of [...meant(term), ...meant(anyFloat(random.some(4)))]) count(name);
    const known = limits(random.between(1, 3));
    if ([...meant(known)].at(-1) !== "exact meaning") throw new Wrong(`reals.mjs does not know what ${known} means`);
    count("limits");
    // The lowest bits of a limited number are lost, and then it's limited again.
    const [low, high] = ends(-60, 60), shifted = known.shr(random.one([1, 2, 5])), again = If(shifted.lt(low), low, If(shifted.gt(high), high, shifted));
    if (!["exact meaning", "meaning"].includes([...meant(again)].at(-1))) throw new Wrong(`reals.mjs does not know what ${again} means`);
}

/** How often each rule was right, and how often z3 had no answer */
export function work(number) {
    random.seed(`terms ${number}`);
    keepLimits(true);
    const counts = {};
    try {
        for (let i = 0; i < 100; i++) checked(name => counts[name] = (counts[name] ?? 0) + 1);
    } catch (reason) {
        if (reason instanceof Wrong) return { failure: reason.message };
        throw reason;
    }
    return { counts };
}

/** A limited byte has a zero byte behind it. That has to be a part of the term unless a proof wants to know limits, because
 * z3 would need very long to find it out in a product. */
function checkZeros() {
    const byte = split(smallerOf(BitVec("x", 32), BitVecVal(255, 32)), 4)[0], both = join([byte, 0]);
    if (simplify(Extract(15, 8, both)).value !== 0n) stop(`${both} doesn't show that its upper half is zero`);
}

async function main() {
    checkMistakes();
    checkZeros();
    checkLimits();
    checkTables();
    checkWays();
    checkChoices();
    const total = {};
    for await (const [, { failure, counts }] of answers(import.meta.url, many(24, i => i))) {
        if (failure) stop(failure);
        for (const [name, count] of Object.entries(counts)) total[name] = (total[name] ?? 0) + count;
    }
    console.log(`Terms which are what their definition says: ${Object.entries(total).sort().map(([name, count]) => `${name} ${count}`).join(", ")}`);
}

if (import.meta.main) await main();
