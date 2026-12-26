// Check what symbolic.mjs knows about the range of numbers. terms.mjs tries random terms, and this all numbers with a few
// bits.
//
// A rule gets numbers of which the range is known, such as -3 to -2 or 1 to 3, or some bits. For no number in there, it may
// say something wrong, neither about the result nor about its range. z3 calculates what is right.
//
// No rule can be missing here: checkSources() looks for all functions of symbolic.mjs that use ranges.
import { readFileSync } from "node:fs";
import { join as path } from "node:path";
import { answers } from "./pool.mjs";
import { LANES, absolute, alwaysSet, clamp, extended, keepLimits, least, lowest, most, setRange, settable, span } from "./symbolic.mjs";
import { BitVec, BitVecVal, Concat, Extract, If, LShR, SignExt, UDiv, UGE, UGT, ULE, ULT, ZeroExt, forget, simplify, substitute } from "./z3.mjs";

const many = (count, f) => Array.from({ length: count }, (_, i) => f(i));
const wider = (signed, bits, x) => (signed ? SignExt : ZeroExt)(bits, x);

/* ---- The rules ---- */

/** A rule about terms with these sizes. plain: what its result has to be. rule: what symbolic.mjs makes of it. isSharp: if
 * several numbers in a range all have the same result, it has to be known. */
const rule = (sizes, plain, rule = plain, isSharp = false) => ({ sizes, plain, rule, isSharp });

/** For most(), least(), span(), settable() and alwaysSet(): what an operation makes of the ranges of its parts */
const KINDS = {
    ZERO_EXT: [rule([4], x => ZeroExt(2, x))],
    SIGN_EXT: [rule([4], x => SignExt(2, x))],
    EXTRACT: [[1, 0], [2, 0], [3, 0], [3, 1], [2, 1], [3, 3]].map(([high, low]) => rule([4], x => Extract(high, low, x))),
    CONCAT: [rule([3, 3], (x, y) => Concat(x, y)), rule([2, 2, 2], (x, y, z) => simplify(Concat(x, y, z)))],
    ITE: [rule([3, 3, 1], (x, y, choice) => If(choice.eq(1), x, y))],
    BADD: [rule([3, 3], (x, y) => x.add(y)), rule([4], x => x.add(x)), rule([2, 2, 2], (x, y, z) => simplify(x.add(y).add(z)))],
    BSUB: [rule([3, 3], (x, y) => x.sub(y)), rule([4], x => x.sub(x))],
    BNEG: [rule([4], x => x.neg())],
    BMUL: [rule([3, 3], (x, y) => x.mul(y)), rule([4], x => x.mul(x)), rule([2, 2, 2], (x, y, z) => simplify(x.mul(y).mul(z)))],
    BSHL: many(6, count => rule([4], x => x.shl(count))),
    BLSHR: many(6, count => rule([4], x => LShR(x, count))),
    BASHR: many(6, count => rule([4], x => x.shr(count))),
    BUDIV: many(16, y => rule([4], x => UDiv(x, y))),
    BSDIV: many(16, y => rule([4], x => x.div(y - 8))),
    BAND: [rule([3, 3], (x, y) => x.and(y))],
    BOR: [rule([3, 3], (x, y) => x.or(y))],
    BXOR: [rule([3, 3], (x, y) => x.xor(y))],
    BNOT: [rule([4], x => x.not())],
};

function limited(value, bits, signed) {
    const [low, high] = signed ? [-(2 ** (bits - 1)), 2 ** (bits - 1) - 1] : [0, 2 ** bits - 1];
    return Extract(bits - 1, 0, If(value.lt(low), low, If(value.gt(high), high, value)));
}

const mask = condition => (x, y) => If(condition(x, y), BitVecVal(-1, x.size), BitVecVal(0, x.size));
const signs = f => [false, true].flatMap(f);

/** Functions which use ranges, by their names in symbolic.mjs */
const FUNCTIONS = {
    lowest: [rule([4], x => Extract(1, 0, x), x => lowest(x, 2)), rule([3, 3], (x, y) => Extract(1, 0, Concat(x, y)), (x, y) => lowest(Concat(x, y), 2)),
        rule([4], x => Extract(4, 0, ZeroExt(4, x)), x => lowest(ZeroExt(4, x), 5))],
    extended: signs(signed => [
        rule([4], x => wider(signed, 4, x), x => extended(x, 8, signed)),
        rule([4], x => wider(signed, 3, Extract(2, 0, x)), x => extended(Extract(2, 0, x), 6, signed)),
        rule([4], x => wider(signed, 1, Extract(1, 0, x)), x => extended(Extract(1, 0, x), 3, signed)),
        rule([4], x => wider(signed, 2, ZeroExt(2, x)), x => extended(ZeroExt(2, x), 8, signed)),
        ...[(x, y) => x.add(y), (x, y) => x.sub(y), (x, y) => x.mul(y)].map(f => rule([3, 3], (x, y) => wider(signed, 3, f(x, y)), (x, y) => extended(f(x, y), 6, signed))),
        ...[(x, y, z) => simplify(x.add(y).add(z)), (x, y, z) => simplify(x.mul(y).mul(z))].map(f =>
            rule([2, 2, 2], (x, y, z) => wider(signed, 4, f(x, y, z)), (x, y, z) => extended(f(x, y, z), 6, signed))),
    ]),
    clamp: signs(signed => [1, 2, 3].map(bits => rule([4], x => limited(x, bits, signed), x => clamp(x, bits, signed), true))),
    absolute: [rule([4], x => If(x.lt(0), x.neg(), x), absolute)],
    oneOf: [rule([3, 3], (x, y) => If(x.lt(y), x, y), LANES.min_s), rule([3, 3], (x, y) => If(x.gt(y), x, y), LANES.max_s)],
    smallerOf: [rule([3, 3], (x, y) => If(ULT(x, y), x, y), LANES.min_u)],
    equal: [rule([3, 3], mask((x, y) => x.eq(y)), LANES.eq), rule([3, 3], mask((x, y) => x.ne(y)), LANES.ne)],
    larger: [rule([3, 3], mask(UGT), LANES.gt_u), rule([3, 3], mask(ULT), LANES.lt_u)],
    atLeast: [rule([3, 3], mask(UGE), LANES.ge_u), rule([3, 3], mask(ULE), LANES.le_u)],
    saturated: signs(signed => [
        rule([3, 3], (x, y) => limited(wider(signed, 3, x).add(wider(signed, 3, y)), 3, signed), LANES[signed ? "add_sat_s" : "add_sat_u"]),
        rule([3, 3], (x, y) => limited(wider(signed, 3, x).sub(wider(signed, 3, y)), 3, signed), LANES[signed ? "sub_sat_s" : "sub_sat_u"]),
    ]),
    multiply: [rule([3, 3], (x, y) => x.mul(y), LANES.mul)],
};
const RULES = [KINDS, FUNCTIONS].flatMap(all => Object.entries(all).flatMap(([name, rules]) => rules.map((rule, i) => ({ ...rule, name: `${name} ${i + 1}` }))));

/** Those that need whole bytes, and what follows from ranges when a program is executed */
const ELSEWHERE = {
    "terms.mjs": ["byte", "join", "forHalves", "Machine"],
    "instructions.mjs": ["applied", "relaxedProduct", "relaxedDot"],
};
const GENERAL = ["most", "exactMost", "least", "exactLeast", "span", "exactSpan", "fits", "settable", "alwaysSet", "knownBits", "setRange"];

/* ---- All numbers ---- */

const signedOf = (number, bits) => number < 1 << bits - 1 ? number : number - (1 << bits);

/** Terms of which the ranges are known: numbers from a to b without a sign, from c to d with one, or both */
function ranges(bits, nameOf) {
    const half = 1 << bits - 1, parts = start => [[], ...many(half, a => many(half - a, i => many(i + 1, x => start + a + x))).flat()];
    return parts(0).flatMap(low => parts(half).map(high => [...low, ...high])).filter(numbers => numbers.length).map((numbers, i) => {
        const variable = BitVec(nameOf(i), bits), all = numbers.map(x => signedOf(x, bits));
        setRange(variable, [Math.min(...all), Math.max(...all)].map(BigInt), BigInt(numbers.at(-1)), BigInt(numbers[0]));
        return { term: variable, variable, numbers: numbers.map(x => [x, x]), isRange: numbers.length > 1 };
    });
}

/** Terms with some known bits. The numbers are pairs of one for the variable in it and one for the term. */
function patterns(bits, nameOf) {
    const all = 1 << bits;
    return many(all, open => many(all, set => [open, set])).flat().filter(([open, set]) => !(open & set)).map(([open, set], i) => {
        const variable = BitVec(nameOf(i), bits);
        return { term: variable.and(open | set).or(set), variable, numbers: many(all, x => [x, x & open | set]) };
    });
}

/** What terms are for each number of their variables, as numbers without a sign. The names have the number of a range
 * behind them, which doesn't matter. So most of them look like an earlier one. */
class Results {
    #known = new Map();

    of(term, variables) {
        const text = String(term).replaceAll(/\b(number\d)_\d+\b/g, "$1");
        if (!this.#known.has(text)) {
            const count = variables.reduce((bits, x) => bits + x.size, 0);
            this.#known.set(text, many(1 << count, i => {
                const pairs = variables.toReversed().map(x => {
                    const pair = [x, BitVecVal(i & (1 << x.size) - 1, x.size)];
                    i >>= x.size;
                    return pair;
                });
                return Number(simplify(substitute(term, pairs)).value);
            }));
        }
        return this.#known.get(text);
    }
}

/** All ways to take one from each list */
const choices = ([first, ...others]) => first ? first.flatMap(x => choices(others).map(rest => [x, ...rest])) : [[]];

/** What is wrong with a rule, or how often it was right */
function check({ sizes, plain, rule, isSharp }) {
    const results = new Results();
    // 0 and 1 without a range are for a choice.
    const inputs = sizes.map((bits, k) => {
        if (bits > 1) return [...ranges(bits, i => `number${k}_${i}`), ...patterns(bits, i => `number${k}_${10000 + i}`)];
        const choice = BitVec("choice", 1);
        return [{ variable: choice, term: choice, numbers: [[0, 0], [1, 1]] }];
    });
    let count = 0;
    for (const chosen of choices(inputs)) {
        const terms = chosen.map(x => x.term), variables = chosen.map(x => x.variable), expected = plain(...terms), found = rule(...terms);
        const right = results.of(expected, variables), own = found === expected ? right : results.of(found, variables), { size } = found;
        const [low, high] = span(found).map(Number), [floor, top, some, always] = [least, most, settable, alwaysSet].map(f => Number(f(found)));
        const seen = new Set();
        for (const numbers of choices(chosen.map(x => x.numbers))) {
            const at = numbers.reduce((all, [x], k) => all << sizes[k] | x, 0), result = right[at], number = signedOf(result, size);
            const wrong = own[at] !== result ? "the result" : number < low || number > high ? `the range from ${low} to ${high}`
                : result < floor || result > top ? `the range from ${floor} to ${top} without a sign` : result & ~some || (result & always) !== always ? "the bits" : null;
            if (wrong) {
                const about = chosen.map(({ numbers }) => `[${[...new Set(numbers.map(([, x]) => x))]}]`).join(" and ");
                return `${wrong} of ${found} is wrong: it is ${result} for ${numbers.map(([, x]) => x)}, if the numbers are in ${about}`;
            }
            seen.add(result);
            count++;
        }
        if (isSharp && chosen.every(x => x.isRange) && seen.size === 1 && low !== high) return `the result ${[...seen]} of ${found} is always the same, and nobody knows it`;
    }
    return count;
}

/** A rule with a mistake that symbolic.mjs once had: without its sign, -1 is larger than all others. But it becomes 0. */
function wrongLimit(value) {
    const result = If(value.lt(0), 0, If(value.gt(3), 3, value)), floor = least(value);
    setRange(result, [0n, 3n], 3n, floor < 3n ? floor : 3n);
    return result;
}

export function work(number) {
    forget();
    keepLimits(true);
    return check(number < 0 ? rule([4], x => If(x.lt(0), 0, If(x.gt(3), 3, x)), wrongLimit) : RULES[number]);
}

/* ---- No other rules ---- */

/** The functions and tables of a file, with their text */
function declarations(text) {
    const starts = [...text.matchAll(/^(?:export )?(?:function\*?|const|class|let) (\w+)/gm)];
    return starts.map((start, i) => [start[1], text.slice(start.index, starts[i + 1]?.index)]);
}

function checkSources() {
    const all = declarations(readFileSync(path(import.meta.dirname, "symbolic.mjs"), "utf8")), found = new Map(all), missing = [];
    const known = new Set([...GENERAL, ...Object.keys(FUNCTIONS), ...Object.values(ELSEWHERE).flat()]);
    for (const [name, text] of all) {
        // The comment in front of the next function belongs to that one.
        const code = text.replace(/\/\*\*(?:(?!\*\/)[^])*\*\/\s*$/, "");
        if (/\b(?:most|least|span|fits|settable|alwaysSet|knownBits|exact\w+|setRange)\(|\b(?:SPANS|BOUNDS|FLOORS)\.set/.test(code) && !known.has(name)) missing.push(name);
    }
    for (const name of known) if (!found.has(name)) missing.push(`${name}, which isn't there`);
    for (const name of ["exactMost", "exactLeast", "exactSpan", "knownBits"]) {
        for (const [, kind] of found.get(name).matchAll(/\bOp\.(\w+)/g)) if (!KINDS[kind]) missing.push(`Op.${kind} in ${name}()`);
    }
    if (missing.length) throw new Error(`ranges.mjs doesn't check these rules of symbolic.mjs: ${missing.join(", ")}`);
}

async function main() {
    checkSources();
    const jobs = [-1, ...many(RULES.length, i => i)], wrong = [];
    let total = 0;
    for await (const [i, answer] of answers(import.meta.url, jobs)) {
        const name = RULES[jobs[i]]?.name;
        if (!name && typeof answer === "number") wrong.push("Nobody notices a wrong limit.");
        else if (name && typeof answer !== "number") wrong.push(`${name}: ${answer}`);
        else if (name) total += answer;
    }
    if (wrong.length) {
        console.error(wrong.join("\n"));
        process.exit(1);
    }
    console.log(`${RULES.length} rules about ranges are right for all numbers with a few bits, ${total} cases.`);
}

if (import.meta.main) await main();
