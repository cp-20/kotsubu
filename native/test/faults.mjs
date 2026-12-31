// Statements that prove.mjs has to refuse, before it proves anything else, and the reasons. This is the proof that it can
// tell right from wrong.
//
// The functions are in faults.c. Fault 0 is always the right code, which has to be accepted with the same formula. Some
// formulas are wrong instead.
import { CLOSE, alphaOfFour, byte, casesOf, chosen, colorsOfFour, inPairs, low8, many, meanColor, sameExcept, samples, signed, unfiltered, whole, zip } from "./formulas.mjs";
import { Fraction } from "./fraction.mjs";
import { Assumption, Near, Real, Weighted, cosine } from "./reals.mjs";
import { ABOVE, IN, OUT, join, term } from "./symbolic.mjs";
import { BitVecVal, Extract, If, LShR, Sum, UDiv, UGT, ULT, ZeroExt, simplify, substitute } from "./z3.mjs";

export const FAULTS = [];
const word = x => BitVecVal(x, 32);
const WRONG = "is wrong for", STRAY = "which is no input", SILENT = "nothing says what";
const FAR = "can be wrong by", LARGE = "may not fit";
// Functions with a way that no proof goes
export const UNSEEN = ["rare_size"];

/** Cases with the reasons why they are refused, or null at their end. name: the function in faults.c */
function fault(cases, f, name) {
    FAULTS.push(...casesOf("FAULTS", cases.map(values => values.slice(0, -1)), f, name).map((job, i) => ({ ...job, reason: cases[i].at(-1) })));
}

// Overlapping writes must keep the old byte at other addresses. Checking a finite number of destinations never
// allows an unexamined choice or a computed store to ordinary output memory.
// Check both original writes even when one overwrites the other. The last three changes are to the formula alone.
fault([[0, 4, null], [1, 4, WRONG], [2, 4, WRONG], [0, 4, 1, null], [0, 4, 2, WRONG], [0, 4, 3, WRONG], [0, 4, 4, WRONG], [0, 3, "could not enumerate all stack destinations"],
    [3, 4, "a computed destination is not entirely on the stack"]], function* packed_entries(execute, wrong, choices, record = 0) {
    const prepare = m => {
        m.stackChoices = choices;
        if (record) m.storeLog = [];
        m.input = samples(m, "x", IN, 16);
        return [IN, OUT, wrong];
    };
    for (const m of execute(prepare)) {
        const x = m.input, want = x.slice(0, 8);
        for (const k of [0, 1]) {
            const start = x[k].and(3).add(k);
            for (let i = 0; i < 4; i++) for (let j = 0; j < 4; j++) {
                const at = i + j + k;
                want[at] = If(start.eq(i + k), x[8 + k * 4 + j], want[at]);
            }
        }
        yield* zip(m.read(OUT, 8), want);
        if (record) {
            const writes = m.storeLog.filter(w => w.choices.length > 1);
            if (writes.length !== 2) throw new Error("expected two variable stack destinations");
            const base = Math.min(...writes[0].choices);
            for (const k of [0, 1]) {
                const { address, choices, parts } = writes[k];
                yield [address, ZeroExt(56, x[record === 2 ? 1 - k : k].and(3)).add(base + k)];
                yield [word(Math.max(...choices)), word(base + k + (record === 3 ? 2 : 3))];
                for (let i = 0; i < 4; i++) yield [term(join([parts[i]]), 8), x[8 + k * 4 + (record === 4 ? 3 - i : i)]];
            }
        }
    }
});

// With 5 pixels, there is no difference between fault 1 and the right code.
fault([[3, 0, null], [9, 0, null], [5, 1, null], [6, 1, WRONG], [4, 2, SILENT], [4, 3, STRAY], [4, 4, STRAY]], function* running_sum(execute, n, wrong) {
    const prepare = m => {
        m.samples = samples(m, "x", IN, 4 * n);
        m.margin(IN + 4 * n, 15);
        return [IN, OUT, n, wrong];
    };
    for (const m of execute(prepare)) {
        const out = m.read(OUT, 4 * n);
        yield* out.map((x, i) => [x, i >= 4 ? m.samples[i].add(out[i - 4]) : m.samples[i]]);
    }
});

fault([[0, null], [1, WRONG], [2, WRONG]], function* flat_average(execute, wrong) {
    const prepare = m => {
        m.raw = samples(m, "raw", IN, 68);
        m.above = samples(m, "above", ABOVE, 68);
        return [IN, ABOVE, OUT, wrong];
    };
    for (const m of execute(prepare)) {
        const out = m.read(OUT, 68);
        yield* zip(out, unfiltered(m.raw, m.above, out, 4, 3));
    }
});

fault([[0, null], [1, WRONG], [2, WRONG], [3, WRONG]], function* short_columns(execute, wrong) {
    const prepare = m => {
        m.rows = samples(m, "sample", IN, 48, 16).map(signed);
        m.weights = [-1, 7, 3, -1, -1, 3, 7, -1];
        m.write(ABOVE, m.weights, 16);
        return [IN, ABOVE, OUT, wrong];
    };
    for (const m of execute(prepare)) {
        for (const y of [0, 1]) for (const x of [0, 1]) {
            const out = m.read(OUT + 32 * y + 16 * x, 4, 32);
            for (const [c, result] of out.entries()) {
                const terms = many(4, i => m.rows[24 * y + inPairs(4 * (2 * x + i) + c)].mul(m.weights[4 * x + i]));
                yield [result, Sum(terms)];
            }
        }
    }
});

fault([[0, null], [1, WRONG], [2, WRONG], [3, WRONG]], function* scaled(execute, wrong) {
    const prepare = m => {
        m.pairs = zip(samples(m, "x", IN, 8), samples(m, "k", ABOVE, 8));
        m.margin(IN + 8, 8);
        m.margin(ABOVE + 8, 8);
        return [IN, ABOVE, OUT, wrong];
    };
    for (const m of execute(prepare)) yield* zip(m.pairs, m.read(OUT, 8)).map(([[x, k], result]) => [whole(result), UDiv(whole(x).mul(whole(k)).add(127), 255)]);
});

// The assumption of png_rows() about hidden pixels leaves enough to notice this.
fault([true, false].flatMap(value => [[value, 0, null], [value, 1, WRONG]]), function* hidden_pixels(execute, value, wrong) {
    const n = 17;
    for (let free = 0; free < n; free++) {
        const prepare = m => {
            m.samples = samples(m, "x", IN, n);
            [m.key] = samples(m, "key", ABOVE, 1);
            m.assumed = [sameExcept(free, m.samples.map(x => x.eq(m.key)), value)];
            return [IN, OUT, ZeroExt(24, m.key), n, wrong];
        };
        for (const m of execute(prepare)) yield* zip(m.read(OUT, n), m.samples).map(([result, x]) => [result, If(x.eq(m.key), byte(1), byte(0))]);
    }
});

const average = (four, half) => low8(LShR(Sum(four.map(whole)).add(half), 2));

fault([[0, null], [1, WRONG], [2, WRONG]], function* averages(execute, wrong) {
    const prepare = m => {
        m.samples = samples(m, "x", IN, 16);
        return [IN, OUT, wrong];
    };
    for (const m of execute(prepare)) yield* m.read(OUT, 4).map((result, i) => [result, average(m.samples.slice(4 * i, 4 * i + 4), 2)]);
});

fault([[0, null], [1, WRONG], [2, WRONG], [3, WRONG]], function* extension(execute, wrong) {
    const prepare = m => {
        m.numbers = samples(m, "x", IN, 3, 32);
        return [IN, OUT, wrong];
    };
    for (const m of execute(prepare)) {
        const [a, b, c] = m.numbers, product = signed(low8(a)).mul(signed(low8(b))).mul(signed(low8(c)));
        // z3 makes one node of these three factors.
        yield [m.read(OUT, 1, 32)[0], wrong === 1 ? a : wrong === 3 ? simplify(product) : a.and(127).add(b.and(127))];
    }
});

fault([[0, null], [1, WRONG], [2, WRONG]], function* larger(execute, wrong) {
    const prepare = m => {
        m.numbers = samples(m, "x", IN, 2, 32);
        return [IN, wrong];
    };
    for (const m of execute(prepare)) {
        const [a, b] = m.numbers;
        yield [m.returned, If(a.gt(b), a, b)];
    }
});

// For reals.mjs
fault([[0, null], [1, FAR], [2, FAR], [3, LARGE]], function* turned(execute, wrong) {
    const prepare = m => {
        m.numbers = samples(m, "x", IN, 8, 16, { used: 11 });
        return [IN, OUT, wrong];
    };
    for (const m of execute(prepare)) {
        yield* m.read(OUT, 4).map((result, i) => new Near(result, new Real([[cosine(1, 8), m.numbers[2 * i]], [cosine(3, 8), m.numbers[2 * i + 1]]], 128), 0.6));
    }
});

// Quotients of sums. From 4 on, the formula is wrong instead of the code. 7: pixels without alpha have a color, as in 3, and
// one statement is about them, too. But they have no quotient.
fault([[0, null], [1, FAR], [2, "nothing is known about a quotient"], [3, WRONG], [4, "some weights can be too large"], [5, "something can be divided by zero"],
    [6, "the result can be from"], [7, "the result has another quotient"]],
function* blended(execute, wrong) {
    const prepare = m => {
        m.pixels = many(4, i => samples(m, `x${i}_`, IN + 4 * i, 4));
        return [IN, OUT, wrong === 7 ? 3 : wrong];
    };
    for (const m of execute(prepare)) {
        const out = m.read(OUT, 4), alphas = alphaOfFour(m.pixels, 4 * 255 - (wrong === 4 ? 1 : 0));
        const alpha = new Near(out[3], new Real([[Fraction.of(1, 4 * 255), alphas]]), CLOSE, { high: wrong === 6 ? 254 : 255 });
        for (const statement of meanColor(out, alpha, colorsOfFour(m.pixels), alphas)) {
            const isNear = statement instanceof Near;
            if (wrong === 5 && isNear) statement.where = null;
            if (wrong !== 7 || isNear) yield statement;
        }
        if (wrong === 7) yield new Near(out[0], new Real([], 128), 128);
    }
});

// These numbers only fit because their sums and differences are small.
fault([[0, null], [1, LARGE], [2, "an example is not what the proof assumes"], [3, "nobody says which numbers are examples"]], function* sums_with_limits(execute, wrong) {
    const prepare = m => {
        m.numbers = samples(m, "x", IN, 2, 16);
        m.assumptions = [new Assumption(m.numbers.map(x => [1, x]), wrong === 1 ? 1 << 15 : 1 << 14)];
        if (wrong !== 3) m.choose = () => wrong === 2 ? { x0: 12345, x1: 65536 - 6789 } : { x0: 1234, x1: 65536 - 5678 };
        return [IN, OUT];
    };
    for (const m of execute(prepare)) yield new Near(m.read(OUT, 1, 16)[0], new Real(m.numbers.map(x => [1, x])), 0, { low: -(1 << 14), high: 1 << 14 });
}, "one_sum");

// The first limit only does nothing if both numbers are small.
fault([[0, null], [1, "the result can be from"]], function* limited_twice(execute, large) {
    const prepare = m => {
        [m.a, m.b] = [["a", IN], ["b", ABOVE]].map(([name, start]) => samples(m, name, start, 4, 16, { used: large ? 0 : 15 }));
        return [IN, ABOVE, OUT];
    };
    for (const m of execute(prepare)) {
        yield* zip(m.read(OUT, 4, 16), m.a, m.b).map(([result, a, b]) => new Near(result, new Real([[1, a], [1, b]], 10000), 0, { low: -32768, high: 32767 }));
    }
});

// Bytes from 16 to 235. The wrong code compares them as if they had a sign.
fault([[0, null], [1, LARGE]], function* limited_bytes(execute, wrong) {
    const prepare = m => {
        m.bytes = samples(m, "x", IN, 16);
        return [IN, OUT, wrong];
    };
    for (const m of execute(prepare)) {
        yield* zip(m.read(OUT, 16), m.bytes).map(([result, x]) => new Near(result, new Real([[1, whole(x)]]), 0, { low: 16, high: 235 }));
    }
});

// A rule of symbolic.mjs once forgot the same as this code: -5 is above 100 without its sign, but it becomes 0 in a byte. So
// it believed that no byte is below 50, as this formula says for 2.
fault([[0, null], [1, WRONG], [2, WRONG]], function* hidden_zeros(execute, wrong) {
    const prepare = m => {
        m.samples = samples(m, "x", IN, 8);
        return [IN, OUT, wrong === 1 ? 1 : 0];
    };
    for (const m of execute(prepare)) {
        yield* zip(m.read(OUT, 8), m.samples).map(([result, x]) => [result, wrong === 2 ? byte(0) : If(x.eq(0), byte(255), byte(0))]);
    }
});

// The formulas are what x86 does, also for operands with a fault.
fault([0, 1, 2, 3].flatMap(kind => [[kind, 0, null], [kind, 1, WRONG]]), function* relaxed(execute, kind, wrong) {
    const bits = kind === 0 || kind === 3 ? 8 : 16;
    const prepare = m => {
        [m.a, m.b, m.c] = ["a", "b", "c"].map((name, i) => samples(m, name, IN + 16 * i, 128 / bits, bits));
        return [IN, OUT, kind, wrong];
    };
    for (const m of execute(prepare)) {
        const out = m.read(OUT, 128 / bits, bits), low16 = x => Extract(15, 0, x);
        if (kind === 0) {
            yield* zip(out, m.b.map(y => y.and(wrong ? 31 : 0x8f))).map(([x, y]) => [x, If(y.lt(0), 0, chosen(y.and(15), m.a))]);
        } else if (kind === 1) {
            yield* zip(out, m.a, m.b).map(([x, a, b]) => [x, low16(signed(a).mul(signed(wrong ? b : b.or(1))).add(1 << 14).shr(15))]);
        } else if (kind === 2) {
            const masks = zip(m.b, m.c).map(([b, c]) => wrong ? c : If(b.gt(c), BitVecVal(-1, 16), 0));
            yield* zip(out, m.a, m.b, masks).map(([x, a, b, y]) => [x, a.and(y).or(b.and(y.not()))]);
        } else {
            const small = m.b.map(y => wrong ? If(UGT(y, 128), 128, y) : y.and(127)), products = zip(m.a, small).map(([x, y]) => signed(x).mul(whole(y)));
            yield* many(8, i => [m.read(OUT, 8, 16)[i], low16(products[2 * i].add(products[2 * i + 1]))]);
        }
    }
});

// For 2^31, x86 has another result than trunc_sat.
fault([[3, null], [31, WRONG]], function* relaxed_cast(execute, power) {
    const prepare = m => {
        m.write(IN, Array(4).fill(BitVecVal((127 + power) * 2 ** 23, 32)), 32);
        return [IN, OUT];
    };
    for (const m of execute(prepare)) yield* m.read(OUT, 4, 32).map(x => [x, 2 ** power]);
});

// A CPU may do something else each time.
fault([[WRONG]], function* relaxed_twice(execute) {
    const prepare = m => {
        samples(m, "x", IN, 32);
        return [IN, OUT];
    };
    for (const m of execute(prepare)) yield* m.read(OUT, 16).map(x => [x, 0]);
});

fault([[1, STRAY]], function* state(execute, wrong) {
    const prepare = m => {
        m.numbers = samples(m, "x", IN, 1, 32);
        return [IN, wrong];
    };
    for (const m of execute(prepare)) yield [m.returned, m.numbers[0]];
});

fault([[null]], function* rare_size(execute) {
    const prepare = m => {
        m.numbers = samples(m, "x", IN, 1, 32);
        return [IN, 1];
    };
    for (const m of execute(prepare)) yield [m.returned, m.numbers[0]];
});

/* ---- Wrong formulas for right functions ---- */

// With cuts: right, a range that is too small, a formula that is wrong for one value on the way, the other factor in the second
// pair, whose calculation is the same as that of the first one, and a value that isn't always the same as another one
fault([[255, 128, 0, 1, null], [200, 128, 0, 1, "a value on the way can be outside of its range"], [255, 129, 0, 1, WRONG], [255, 128, 1, 1, WRONG],
    [255, 128, 0, 2, "a value on the way can be something else"]], function* chained(execute, most, limit, other, mostMoves) {
    const prepare = m => {
        m.samples = samples(m, "x", IN, 7);
        return [IN, OUT];
    };
    for (const m of execute(prepare)) {
        const [a, b, c, ...pairs] = m.samples.map(whole), inner = a.mul(b), first = LShR(inner, 8).add(1), moves = If(ULT(first, limit), word(1), word(0)), double = first.shl(moves), same = first.shl(mostMoves === 1 ? moves : 1);
        const [result, ...others] = m.read(OUT, 3, 32);
        yield [result, double.mul(c), [[{ term: inner, low: 0, high: 65025 }], [{ term: first, low: 1, high: most }, { term: double, low: 2, high: 256, same }, { term: moves, low: 0, high: 1, few: true }]]];
        for (const [i, x] of others.entries()) {
            const [d, e] = i && other ? pairs.slice(2 * i).reverse() : pairs.slice(2 * i);
            yield [x, d.mul(e.add(1)), [[{ term: e.add(1), low: 1, high: 256 }]]];
        }
    }
});

// A jump whose place depends on the data
fault([[0, null], [1, WRONG]], function* many_ways(execute, wrong) {
    const prepare = m => {
        m.numbers = samples(m, "x", IN, 4);
        return [IN, wrong];
    };
    for (const m of execute(prepare)) {
        const [way, a, b, c] = m.numbers.map(whole);
        yield [m.returned, chosen(way, [a, b.mul(3), a.xor(b), a.add(b), c, c.sub(a)])];
    }
});

// What a branch says about the inputs
fault([[0, null], [1, FAR]], function* without_zero(execute, wrong) {
    const prepare = m => {
        m.numbers = samples(m, "x", IN, 4);
        return [IN, OUT, wrong];
    };
    for (const m of execute(prepare)) {
        const fixed = m.fixed(m.numbers), here = x => substitute(x, fixed), [v, a, w, b] = m.numbers.map(x => whole(here(x)));
        yield new Near(here(m.read(OUT, 1, 32)[0]), new Real([[1, new Weighted([[v, a], [w, b]], 2 * 255)]]), 0, { high: 2 * 255 * 255 });
    }
});

/** Cases about a run of averages() without a fault. f gets four samples and the result for each of four places. */
function aboutAverages(cases, f) {
    const all = {
        *[f.name](execute, ...values) {
            const prepare = m => {
                m.samples = samples(m, "x", IN, 16);
                return [IN, OUT, 0];
            };
            for (const m of execute(prepare)) yield* f(m.read(OUT, 4).map((result, i) => [m.samples.slice(4 * i, 4 * i + 4), result]), ...values);
        },
    };
    fault(cases, all[f.name], "averages");
}

aboutAverages([[3, WRONG], [1, WRONG]], function* rounding(places, half) {
    yield* places.map(([four, x]) => [x, average(four, half)]);
});

aboutAverages([[SILENT]], function* one_is_missing(places) {
    yield* places.slice(0, 3).map(([four, x]) => [x, average(four, 2)]);
});

aboutAverages([[SILENT]], function* nothing_about_results([[four, x]]) {
    yield whole(four[0]).le(255);
    yield whole(x).le(255);
});

aboutAverages([["a formula has a result which nothing has proven before"]], function* circle(places) {
    yield* places.map(([, x]) => [x, x]);
});

fault([[0, "there are more ways"], [1, "nothing was executed"]], function* few_ways(execute, nothing) {
    const prepare = m => {
        m.numbers = samples(m, "x", IN, 2, 32);
        return [IN, 0];
    };
    if (nothing) return;
    const { value: m } = execute(prepare).next(), [a, b] = m.numbers;
    yield [m.returned, If(a.gt(b), a, b)];
}, "larger");

// Red and green of the same brightness change places. The change of one pixel can't hide that of another one, whatever their alpha is.
fault([[0, null], [1, WRONG]], function* swapped_colors(execute, wrong) {
    const RED = 0xff0000, GREEN = 0x008200;
    const prepare = m => {
        const alpha = many(16, i => i % 2 ? ZeroExt(24, m.unknown(`alpha${i}`, 8)).shl(24) : word(0xff000000));
        for (const [k, at] of [IN, ABOVE].entries()) m.write(at, alpha.map((a, i) => word(i % 2 === k ? RED : GREEN).or(a)), 32);
        m.choose = () => Object.fromEntries(many(8, i => [`alpha${2 * i + 1}`, 1]));
        return [IN, ABOVE, 25, wrong];
    };
    for (const m of execute(prepare)) yield [m.returned, 0];
});
