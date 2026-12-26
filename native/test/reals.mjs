// Prove that results are near real numbers, for all inputs.
//
// Definitions with cosines or square roots have no exact results, so formulas.mjs says how far away from them a function
// may be. Here, a term of symbolic.mjs stands for the number that it means: a sum of factors times unknown numbers, each
// of them somewhere from -1 to 1. Some come from the inputs, and each step that rounds adds one. The largest distance
// between two such sums is the sum of the differences of their factors. This needs no solver.
//
// A bit vector only means the exact result of a calculation if that is not too large for it. The sums show that, too.
// Otherwise this refuses to say anything.
//
// A product of two unknown numbers is an unknown number, too, which has both names. So weights and samples can both be
// unknown. Such sums say too little about their range, which is what Weighted is for. A quotient of two sums is no sum.
// If a definition has one, it is an unknown number itself, see Share.
//
// Floats have 24 bits, so each of their operations moves a number by at most half of the last one.
//
// terms.mjs checks this file with random terms and numbers.
import * as z3 from "./z3.mjs";
import { Fraction, divisor, floorDiv, squareRoot } from "./fraction.mjs";
import { most, span } from "./symbolic.mjs";

const { Op } = z3, { min, max } = Fraction;
const FINE = 1n << 80n; // Real factors are rounded to multiples of 1 / FINE.
const NONE = Fraction.of(0);

/** Why nothing is known about a term */
export class Unclear extends Error {}

/** The square root of a fraction */
export function root(x) {
    return new Fraction(squareRoot(Fraction.of(x).mul(FINE * FINE).floor()), FINE);
}

const COSINES = new Map();

/** cos(pi * k / n) for a power of two n, from the formula for half of an angle */
export function cosine(k, n) {
    k %= 2 * n;
    if (k > n) k = 2 * n - k;
    if (2 * k > n) return cosine(n - k, n).neg();
    if (k === 0) return Fraction.of(1);
    if (2 * k === n) return NONE;
    const key = `${k} ${n}`;
    if (!COSINES.has(key)) COSINES.set(key, root(cosine(2 * k, n).add(1).div(2)));
    return COSINES.get(key);
}

/** Columns become rows. */
export const turned = rows => rows[0].map((_, i) => rows.map(row => row[i]));

/** Whether two matrices belong to opposite calculations, except for the errors of factors which are no fractions */
export function checkOpposite(rows, inverse) {
    const columns = turned(rows), tiny = Fraction.of(1, 1n << 60n);
    inverse.forEach((row, i) => columns.forEach((column, k) => {
        const total = row.reduce((sum, x, j) => sum.add(Fraction.of(x).mul(column[j])), NONE);
        if (total.sub(i === k ? 1 : 0).abs().gt(tiny)) throw new Unclear("these factors don't belong to the opposite calculation");
    }));
}

/* ---- Sums ---- */

let names = 0;
// Which unknown numbers aren't all large: without their signs, those of a group are at most 1 together.
const groups = new Map();

/** The largest value of a sum of factors times unknown numbers */
function radiusOf(parts) {
    let sum = NONE;
    const largest = new Map();
    for (const [name, factor] of parts) {
        const group = groups.get(name);
        if (group === undefined) sum = sum.add(factor.abs());
        else largest.set(group, max(largest.get(group) ?? NONE, factor.abs()));
    }
    return [...largest.values()].reduce((a, b) => a.add(b), sum);
}

/** start + factor * unknown + ... Each unknown number is from -1 to 1. The product of two others has both of their
 * names. within is what else is known about the range of the sum. After all that, the number can be limited to the range
 * in cut. */
class Sum {
    constructor(start = 0, parts = new Map(), { cut = null, within = null } = {}) {
        this.start = Fraction.of(start);
        this.parts = parts;
        this.cut = cut;
        const radius = radiusOf(parts);
        const low = this.start.sub(radius), high = this.start.add(radius);
        this.within = within ? [max(low, within[0]), min(high, within[1])] : [low, high];
    }

    add(other) {
        if (!(other instanceof Sum)) other = new Sum(other);
        if (other.cut) return other.cut && this.cut ? this.#refuse() : other.add(this);
        if (this.cut && other.parts.size) this.#refuse();
        const parts = new Map(this.parts);
        for (const [name, factor] of other.parts) parts.set(name, parts.has(name) ? parts.get(name).add(factor) : factor);
        return new Sum(this.start.add(other.start), parts, { cut: this.cut?.map(x => x.add(other.start)), within: this.within.map((x, i) => x.add(other.within[i])) });
    }

    #refuse() {
        throw new Unclear("something is added to a limited number");
    }

    mul(factor) {
        factor = Fraction.of(factor);
        if (factor.isZero) return new Sum();
        const scaled = ends => {
            const both = ends?.map(x => x.mul(factor));
            return factor.lt(0) ? both?.reverse() : both;
        };
        return new Sum(this.start.mul(factor), new Map([...this.parts].map(([name, x]) => [name, x.mul(factor)])), { cut: scaled(this.cut), within: scaled(this.within) });
    }

    sub(other) {
        return this.add(other instanceof Sum ? other.mul(-1) : Fraction.of(other).neg());
    }

    /** The product of two sums */
    times(other) {
        if (this.cut || other.cut) throw new Unclear("a limited number is multiplied");
        const parts = new Map();
        for (const [a, x] of [["", this.start], ...this.parts]) {
            for (const [b, y] of [["", other.start], ...other.parts]) {
                const both = [...namesIn(a), ...namesIn(b)].sort((a, b) => a - b), name = both.join();
                if (both.length > 2) throw new Unclear("a product has three unknown numbers");
                parts.set(name, (parts.get(name) ?? NONE).add(x.mul(y)));
            }
        }
        const start = parts.get(""), ends = this.within.flatMap(x => other.within.map(y => x.mul(y)));
        parts.delete("");
        return new Sum(start, parts, { within: [min(...ends), max(...ends)] });
    }

    /** What has to be added to the other one, if that is the same for all inputs, or null */
    difference(other) {
        if (this.cut || other.cut) return null;
        for (const [name, factor] of this.parts) if (!factor.eq(other.parts.get(name) ?? NONE)) return null;
        for (const [name, factor] of other.parts) if (!factor.isZero && !this.parts.has(name)) return null;
        return this.start.sub(other.start);
    }

    /** This, or the nearest number from low to high. If there is a limit already, the same happens to its ends. */
    limited(low = -Infinity, high = Infinity) {
        [low, high] = [Fraction.of(low), Fraction.of(high)];
        const [least, largest] = this.range();
        if (low.le(least) && largest.le(high)) return this;
        const ends = this.cut ?? [Fraction.INFINITY.neg(), Fraction.INFINITY];
        return new Sum(this.start, this.parts, { cut: ends.map(end => min(max(end, low), high)), within: this.within });
    }

    /** The least and the largest number */
    range() {
        return this.cut ? this.within.map(x => max(min(x, this.cut[1]), this.cut[0])) : this.within;
    }
}

const namesIn = name => name ? name.split(",").map(Number) : [];

/** An unknown number in this range */
export function between(low, high, name) {
    [low, high] = [Fraction.of(low), Fraction.of(high)];
    return new Sum(low.add(high).div(2), new Map(high.gt(low) ? [[String(name ?? ++names), high.sub(low).div(2)]] : []));
}

/* ---- Terms ---- */

const isExtension = term => term.kind === Op.SIGN_EXT || term.kind === Op.ZERO_EXT;

/** The two factors of a product without extensions, in any order */
function factorsOf(term) {
    const plain = term.parts.map(x => (isExtension(x) ? x.parts[0] : x).at);
    return plain.length === 2 ? plain.sort((a, b) => a - b).join() : null;
}

const view = new DataView(new ArrayBuffer(4));

/** A constant float as a fraction */
export function floatValue(x) {
    const { value } = z3.simplify(z3.fpToIEEEBV(x));
    if (value === null || (value >> 23n & 255n) === 255n) throw new Unclear("a constant is not a finite number");
    view.setUint32(0, Number(value));
    return Fraction.of(view.getFloat32(0));
}

function isFloat(x) {
    return !x.isFinite || Fraction.of(Math.fround(x.toNumber())).eq(x);
}

/** 2 to any power */
const power = n => n < 0 ? new Fraction(1n, 1n << BigInt(-n)) : new Fraction(1n << BigInt(n));
const bitLength = x => x ? x.toString(2).length : 0;

/** How far a number up to x is from the nearest float, at most */
function halfOfLastBit(x) {
    if (x.ge(power(127))) throw new Unclear("a float can be infinite");
    if (x.lt(power(-126))) return power(-150);
    let size = bitLength(x.above) - bitLength(x.below);
    if (x.lt(power(size))) size--;
    return power(size - 24);
}

/** The numbers of above * (factor / below), for floats from whole ones */
function divided(x) {
    if (x.kind !== Op.FPA_MUL) return null;
    const [, first, second] = x.parts;
    for (const [a, b] of [[first, second], [second, first]]) {
        if (b.kind !== Op.FPA_DIV || !z3.isFloatNumber(b.parts[1])) continue;
        const whole = [a, b.parts[2]].filter(y => y.kind === Op.FPA_TO_FP && y.parts.length === 2 && y.parts[1].size).map(y => y.parts[1]);
        if (whole.length === 2) return [floatValue(b.parts[1]), ...whole];
    }
    return null;
}

/** What is limited to positive numbers here */
function positivePart(x) {
    if (x.kind === Op.ITE && x.parts[0].kind === Op.FPA_LT) {
        const [condition, yes, no] = x.parts, [low, value] = condition.parts;
        if (z3.isFloatNumber(low) && floatValue(low).isZero && yes === value && no === low) return value;
    }
    return null;
}

/** What has the opposite highest bit, and is the same otherwise */
function flipped(term) {
    const without = x => {
        if (x.kind !== Op.BXOR || x.parts.length !== 2) return null;
        const [a, b] = x.parts, top = 1n << BigInt(x.size - 1);
        return b.value === top ? a : a.value === top ? b : null;
    };
    if (term.kind === Op.CONCAT && term.parts.length === 2) {
        // Vectors are treated byte by byte.
        const low = term.parts[1], high = without(term.parts[0]);
        if (high !== null && high.kind === Op.EXTRACT && low.kind === Op.EXTRACT) {
            const whole = low.parts[0];
            if (whole === high.parts[0] && high.params[0] === term.size - 1 && high.params[1] === low.size && low.params[1] === 0 && whole.size === term.size) return whole;
        }
    }
    return without(term);
}

/** x if this is x, or zero if x is zero */
function zeroOr(condition, yes, no) {
    if (condition.kind === Op.DISTINCT) [yes, no] = [no, yes];
    else if (condition.kind !== Op.EQ) return null;
    const [x, zero] = condition.parts;
    return zero.size && zero.value === 0n && yes.value === 0n && smallest(x) === smallest(no) ? no : null;
}

/** The terms that make a sum or a difference, and how often each one is added. What is added and taken away again is not
 * there. */
function summands(term) {
    const counts = new Map(), todo = [[term, 1]];
    while (todo.length) {
        const [part, sign] = todo.pop();
        if (part.kind === Op.BADD || part.kind === Op.BSUB) {
            const [first, ...others] = part.parts;
            todo.push([first, sign], ...others.map(x => [x, part.kind === Op.BADD ? sign : -sign]));
        } else {
            counts.set(part, (counts.get(part) ?? 0) + sign);
        }
    }
    return [...counts].filter(([, count]) => count);
}

/** A term that is the same number, without zeros above it */
function smallest(term) {
    while (term.kind === Op.ZERO_EXT || term.kind === Op.EXTRACT && term.params[1] === 0 && most(term.parts[0]) < 1n << BigInt(term.size)) term = term.parts[0];
    return term;
}

/** How many of the lowest bits are certainly zero, if so many are known */
const zerosOf = (count, value) => value ? bitLength(value & -value) - 1 : count;

/** What terms mean. known has sums for some of the inputs, or for products of two of them, as pairs of a term and a sum.
 * Such a product has to be large enough for each result: signed(a) * whole(b) with 32 bits, for example. learn() adds
 * what a statement knows about sums and quotients. If one of them is given as `negative`, all of this is only about
 * inputs where that sum is not positive. */
export class Meaning {
    sums = { signed: new Map(), unsigned: new Map(), float: new Map() };
    ranges = new Map();
    shares = new Map();
    certain = new Map();

    constructor(known = [], negative = null) {
        this.known = new Map(known.map(([term, meaning]) => [factorsOf(term) ?? term, [term, meaning]]));
        this.negative = negative;
    }

    /** Weighted sums and quotients */
    learn(things) {
        for (const thing of things) {
            if (thing instanceof Weighted && !this.ranges.has(thing)) {
                const whole = thing.parts.map(([weight, number]) => this.of(weight).times(this.of(number))).reduce((a, b) => a.add(b));
                const [low, high] = thing.range(this);
                this.ranges.set(thing, { whole, low, high: thing === this.negative ? min(high, 0) : high });
            }
            if (thing instanceof Share && !this.shares.has(thing)) this.shares.set(thing, between(0, thing.limit));
        }
    }

    /** The number that a term means */
    of(term, signed = true) {
        let meaning = this.congruent(term, signed);
        for (const { whole, low, high } of this.ranges.values()) {
            const rest = meaning.difference(whole);
            if (rest === null) continue;
            const [least, largest] = meaning.within;
            meaning = new Sum(meaning.start, meaning.parts, { within: [max(least, low.add(rest)), min(largest, high.add(rest))] });
        }
        return this.fitting(meaning, term, signed);
    }

    /** The one of all congruent numbers that fits into the term */
    fitting(meaning, term, signed) {
        const size = 1n << BigInt(term.size), low = signed ? -size / 2n : 0n;
        const by = floorDiv(meaning.range()[0].ceil() - low, size) * size;
        if (by) meaning = meaning.sub(by);
        // Whatever the sum allows, this is a whole number.
        const [least, largest] = meaning.range(), [first, last] = [least.ceil(), largest.floor()];
        if (!(low <= first && first <= last && last <= low + size - 1n)) throw new Unclear(`a number from ${first} to ${last} may not fit into ${term.size} bits`);
        return meaning;
    }

    unknown(term, signed) {
        return between(...(signed ? span(term) : [0n, most(term)]));
    }

    /** A number that is the same as the term, or differs by a multiple of 2 to the power of its size. signed says which
     * one is preferred. */
    congruent(term, signed) {
        const sums = signed ? this.sums.signed : this.sums.unsigned;
        if (!sums.has(term)) sums.set(term, this.calculated(term, signed));
        return sums.get(term);
    }

    calculated(term, signed) {
        const { kind, parts, size } = term;
        if (term.value !== null) return new Sum(signed ? term.signed : term.value);
        if (this.known.has(term)) return this.known.get(term)[1];
        if (kind === Op.BADD || kind === Op.BSUB) return summands(term).reduce((sum, [part, count]) => sum.add(this.congruent(part, signed).mul(count)), new Sum());
        if (kind === Op.BNEG) return this.congruent(parts[0], signed).mul(-1);
        if (kind === Op.BMUL) {
            const others = parts.filter(part => part.value === null);
            if (others.length > 1) return this.product(term, signed);
            const factor = parts.reduce((all, part) => part.value === null ? all : all * part.signed, 1n);
            return others.length ? this.congruent(others[0], signed).mul(factor) : new Sum(factor);
        }
        if (kind === Op.BSHL && parts[1].value !== null) return this.congruent(parts[0], signed).mul(1n << (parts[1].value < size ? parts[1].value : BigInt(size)));
        if (isExtension(term)) return this.of(parts[0], kind === Op.SIGN_EXT);
        if (kind === Op.EXTRACT && !parts[0].parts.length) return this.unknown(term, signed); // Nothing is known about a part of an input.
        if (kind === Op.EXTRACT) return this.floor(this.congruent(parts[0], signed), parts[0], term.params[1]);
        if ((kind === Op.BASHR || kind === Op.BLSHR) && parts[1].value !== null) {
            return this.floor(this.of(parts[0], kind === Op.BASHR), parts[0], parts[1].value < size ? Number(parts[1].value) : size);
        }
        const opposite = flipped(term);
        // The highest bit is worth as much as half of all numbers, with a sign or without one.
        if (opposite !== null) return this.congruent(opposite, !signed).add(1n << BigInt(size - 1));
        if (kind === Op.CONCAT && parts.slice(1).every(part => part.value !== null)) {
            // Constant bits below others
            const low = size - parts[0].size;
            return this.congruent(parts[0], signed).mul(1n << BigInt(low)).add(z3.simplify(z3.Extract(low - 1, 0, term)).value);
        }
        if (kind === Op.FPA_TO_IEEE_BV) {
            // From 2^23 to 2^24, floats are whole numbers, and their bits count them.
            const meaning = this.number(parts[0]), [least, largest] = meaning.range();
            if (!(least.ge(2 ** 23) && largest.lt(2 ** 24))) throw new Unclear(`the bits of a float from ${least.toNumber()} to ${largest.toNumber()} are used as a number`);
            return meaning.sub(2 ** 23).add(0x4b000000);
        }
        if (kind === Op.FPA_TO_SBV) return this.truncated(this.number(parts[1]));
        return kind === Op.ITE ? this.choice(term, signed) : this.unknown(term, signed);
    }

    /** A number without what is behind its point */
    truncated(meaning) {
        const [least] = meaning.range(), rest = new Sum(meaning.start, meaning.parts, { within: meaning.within }).add(between(-1, least.lt(0) ? 1 : 0));
        return new Sum(rest.start, rest.parts, { cut: meaning.cut?.map(end => end.isFinite ? Fraction.of(end.lt(0) ? end.ceil() : end.floor()) : end), within: rest.within });
    }

    choice(term, signed) {
        const [condition, yes, no] = term.parts;
        if (condition.kind === Op.FPA_IS_NAN) {
            this.number(condition.parts[0]); // If this is clear, it is a finite number.
            return this.congruent(no, signed);
        }
        if ((condition.kind === Op.FPA_LT || condition.kind === Op.FPA_GE) && z3.isFloatNumber(condition.parts[1])) {
            // The largest and the smallest whole number stand for floats behind them. Mostly, there are none.
            const end = floatValue(condition.parts[1]), [least, largest] = this.number(condition.parts[0]).range();
            if (condition.kind === Op.FPA_LT ? least.ge(end) : largest.lt(end)) return this.congruent(no, signed);
        }
        const plain = zeroOr(condition, yes, no), limits = Meaning.limitsOf(term);
        if (plain !== null) return this.congruent(plain, signed);
        if (limits) return this.of(limits.value).limited(limits.low, limits.high);
        const hasSign = condition.kind === Op.SLT || condition.kind === Op.SGT;
        if (hasSign || condition.kind === Op.ULT || condition.kind === Op.UGT) {
            const [a, b] = condition.parts;
            for (const [number, limit] of [[a, b], [b, a]]) {
                if (limit.value === null || !(number === yes && limit === no || number === no && limit === yes)) continue;
                // a > b chooses the larger one if it chooses a.
                const larger = (yes === a) === (condition.kind === Op.SGT || condition.kind === Op.UGT);
                const meaning = this.of(number, hasSign), end = hasSign ? limit.signed : limit.value;
                return larger ? meaning.limited(end) : meaning.limited(undefined, end);
            }
        }
        return this.unknown(term, signed);
    }

    /** How many of the lowest bits are the same for all inputs, and their value */
    lowest(term) {
        if (!this.certain.has(term)) {
            let [count, value] = this.calculatedLowest(term);
            count = Math.min(Math.max(count, 0), term.size);
            this.certain.set(term, [count, BigInt.asUintN(count, value)]);
        }
        return this.certain.get(term);
    }

    calculatedLowest(term) {
        const { kind, parts } = term;
        if (term.value !== null) return [term.size, term.value];
        if (kind === Op.BADD || kind === Op.BSUB || kind === Op.BNEG) {
            const known = parts.map(part => this.lowest(part)), [first, ...others] = known.map(([, value]) => value), rest = others.reduce((a, b) => a + b, 0n);
            return [Math.min(...known.map(([count]) => count)), kind === Op.BNEG ? -first : kind === Op.BADD ? first + rest : first - rest];
        }
        if (kind === Op.BMUL) {
            return parts.map(part => this.lowest(part)).reduce(([count, value], [more, other]) =>
                [Math.min(count + zerosOf(more, other), more + zerosOf(count, value)), value * other]);
        }
        if (isExtension(term)) return this.lowest(parts[0]);
        if (kind === Op.CONCAT) {
            let total = 0n, size = 0;
            for (const part of parts.toReversed()) {
                const [count, value] = this.lowest(part);
                total |= value << BigInt(size);
                size += count;
                if (count < part.size) break;
            }
            return [size, total];
        }
        if (kind === Op.EXTRACT || (kind === Op.BSHL || kind === Op.BASHR || kind === Op.BLSHR) && parts[1].value !== null) {
            const [count, value] = this.lowest(parts[0]);
            const by = kind === Op.EXTRACT ? term.params[1] : parts[1].value < term.size ? Number(parts[1].value) : term.size;
            return kind === Op.BSHL ? [count + by, value << BigInt(by)] : [count - by, value >> BigInt(by)];
        }
        return [0, 0n];
    }

    /** A whole number without its lowest bits. That is less by up to (2 ** bits - 1) / 2 ** bits if nothing is known about
     * these. */
    floor(meaning, term, bits) {
        if (bits === 0) return meaning;
        const one = 1n << BigInt(bits), [count, value] = this.lowest(term);
        const lost = count >= bits ? new Sum(-(value & one - 1n)) : between(1n - one, 0n);
        const rest = new Sum(meaning.start, meaning.parts, { within: meaning.within }).add(lost).mul(new Fraction(1n, one));
        // It doesn't matter whether a number is limited before or after this if the limits lose their lowest bits, too.
        const cut = meaning.cut?.map(end => end.isFinite ? Fraction.of(end.div(one).floor()) : end);
        // What is left is a whole number.
        const [least, largest] = rest.within, within = cut ? rest.within : [Fraction.of(least.ceil()), Fraction.of(largest.floor())];
        return new Sum(rest.start, rest.parts, { cut, within });
    }

    /** What clamp() of symbolic.mjs has limited, and to which range */
    static limitsOf(term) {
        const [below, low, rest] = term.parts;
        if (low.value === null || rest.kind !== Op.ITE) return null;
        const [above, high, value] = rest.parts;
        if (high.value === null || below !== value.lt(low) || above !== value.gt(high) || low.signed > high.signed) return null;
        return { value, low: low.signed, high: high.signed };
    }

    /** Of several terms. If two of them are inputs, there may be a sum for it. */
    product(term, signed) {
        const found = this.known.get(factorsOf(term));
        if (!found) {
            try {
                return term.parts.map(part => this.congruent(part, signed)).reduce((a, b) => a.times(b));
            } catch (reason) {
                if (!(reason instanceof Unclear)) throw reason;
                return this.unknown(term, signed);
            }
        }
        const [exact, meaning] = found, kinds = new Map(exact.parts.map(x => [x.parts[0], x.kind]));
        // Only the lowest bits of a product don't depend on how its factors were extended.
        return term.parts.some(factor => isExtension(factor) && kinds.get(factor.parts[0]) !== factor.kind) ? this.unknown(term, signed) : meaning;
    }

    // Floats

    /** What a float means */
    number(x) {
        if (!this.sums.float.has(x)) this.sums.float.set(x, this.calculatedFloat(x));
        return this.sums.float.get(x);
    }

    /** The nearest float. If the number is limited to a range from one float to another, this does not leave it. */
    static rounded(exact) {
        const error = between(-1, 1).mul(halfOfLastBit(max(...exact.range().map(x => x.abs()))));
        if (!exact.cut) return exact.add(error);
        if (!exact.cut.every(isFloat)) throw new Unclear("a limit is no float");
        return new Sum(exact.start, new Map([...exact.parts, ...error.parts]), { cut: exact.cut, within: exact.within.map((x, i) => x.add(error.within[i])) });
    }

    calculatedFloat(x) {
        const { kind, parts } = x;
        if (z3.isFloatNumber(x)) return new Sum(floatValue(x));
        if ((kind === Op.FPA_TO_FP || kind === Op.FPA_TO_FP_UNSIGNED) && parts.length === 2 && parts[1].size) {
            const exact = this.of(parts[1], kind === Op.FPA_TO_FP);
            return max(...exact.range().map(end => end.abs())).le(2 ** 24) ? exact : Meaning.rounded(exact);
        }
        if (kind === Op.FPA_ADD || kind === Op.FPA_SUB) {
            const [a, b] = parts.slice(1).map(part => this.number(part));
            return Meaning.rounded(kind === Op.FPA_ADD ? a.add(b) : a.sub(b));
        }
        if (kind === Op.FPA_MUL) {
            const [, a, b] = parts;
            if (z3.isFloatNumber(b)) return Meaning.rounded(this.number(a).mul(floatValue(b)));
            if (z3.isFloatNumber(a)) return Meaning.rounded(this.number(b).mul(floatValue(a)));
            const found = divided(x);
            return found ? this.quotient(...found) : Meaning.rounded(this.number(a).times(this.number(b)));
        }
        if (kind === Op.FPA_DIV && z3.isFloatNumber(parts[2])) return Meaning.rounded(this.number(parts[1]).mul(Fraction.of(1).div(floatValue(parts[2]))));
        if (kind === Op.ITE && parts[0].kind === Op.FPA_LT) return this.limitedFloat(...parts);
        throw new Unclear(`nothing is known about ${x.name}`);
    }

    /** above * (factor / below), for floats from whole numbers. If a limit is given, the result is limited to a range from
     * zero to there. Each of four operations rounds by up to 2 ** -24 of its result. */
    quotient(factor, above, below, limit = null) {
        [above, below] = [this.of(above), this.of(below)];
        for (const [share, unknown] of this.shares) {
            if (factor.eq(share.factor) && (limit === null ? share.sure : limit.eq(share.limit))
                && above.difference(this.of(share.above.term))?.isZero && below.difference(this.of(share.below.term))?.isZero) {
                const error = share.limit.mul(Fraction.of(5, 1 << 24)).add(power(-100));
                return (above.range()[1].gt(0) ? unknown : new Sum()).add(between(error.neg(), error));
            }
        }
        throw new Unclear("nothing is known about a quotient");
    }

    /** The larger or the smaller one of a number and a constant */
    limitedFloat(condition, yes, no) {
        const [a, b] = condition.parts;
        for (const [number, limit] of [[a, b], [b, a]]) {
            if (!z3.isFloatNumber(limit) || !(number === yes && limit === no || number === no && limit === yes)) continue;
            const value = floatValue(limit), larger = yes === b; // a < b chooses the larger one if it chooses b.
            const positive = larger ? null : positivePart(number), found = positive && divided(positive);
            if (found) return this.quotient(...found, value).limited(0, value);
            const meaning = this.number(number);
            return larger ? meaning.limited(value) : meaning.limited(undefined, value);
        }
        throw new Unclear("nothing is known about a choice between two floats");
    }
}

/* ---- Statements ---- */

/** A term, which means a number with a sign */
class Plain {
    constructor(term) {
        this.term = term;
    }

    /** This, and what it consists of */
    things() {
        return [this];
    }

    terms() {
        return [this.term];
    }

    meaning(meanings) {
        return meanings.of(this.term);
    }

    /** For BigInts instead of the terms, in their order */
    value([x]) {
        return BigInt.asIntN(this.term.size, x);
    }

    /** What has to be true for all inputs */
    claims() {
        return [];
    }
}

/** A sum of weights times numbers, which are pairs of terms with 32 bits. The absolute values of the weights have a sum
 * up to `heaviest`. This says how large the total can be. The number of weights does not. No number is above `largest`, if
 * that's there. Then none may be negative. */
export class Weighted extends Plain {
    constructor(parts, heaviest, largest = null) {
        super(z3.Sum(parts.map(([weight, number]) => weight.mul(number))));
        this.largest = largest;
        this.parts = parts;
        this.heaviest = heaviest;
    }

    /** The parts by their weights. Then many sums have the same claims. */
    sorted() {
        return this.parts.toSorted(([a], [b]) => a.at - b.at);
    }

    claims() {
        const wide = this.sorted().map(([weight]) => z3.SignExt(16, weight));
        const limits = this.largest === null ? [] : this.sorted().map(([, number]) => z3.ULE(number, this.largest));
        return [z3.Sum(wide.map(x => z3.If(x.lt(0), x.neg(), x))).le(this.heaviest), ...limits];
    }

    isPositive() {
        return z3.Sum(this.sorted().map(([weight, number]) => weight.mul(number))).gt(0);
    }

    range(meanings) {
        const [weights, numbers] = [0, 1].map(i => this.parts.map(pair => meanings.of(pair[i]).range()));
        let low = min(0, ...numbers.map(([low]) => low)), high = max(0, ...numbers.map(([, high]) => high));
        if (this.largest !== null) [low, high] = [Fraction.of(0), Fraction.of(this.largest)];
        if (weights.some(([least]) => least.lt(0))) [low, high] = [max(low.neg(), high).neg(), max(low.neg(), high)];
        return [low.mul(this.heaviest), high.mul(this.heaviest)];
    }
}

/** factor * above / below, for two weighted sums, after limiting that to the range from 0 to `limit`, which can be a
 * fraction. below has to be positive. */
export class Share {
    sure = false;

    constructor(factor, above, below, limit) {
        Object.assign(this, { factor, above, below, limit: Fraction.of(limit) });
    }

    things() {
        return [this.above, this.below, this];
    }

    terms() {
        return [this.above.term, this.below.term];
    }

    meaning(meanings) {
        return meanings.shares.get(this);
    }

    value([above, below]) {
        const exact = Fraction.of(BigInt(this.factor) * this.above.value([above])).div(this.below.value([below]));
        return min(max(exact, 0), this.limit);
    }

    claims() {
        return [...this.above.claims(), ...this.below.claims()];
    }

    /** If these are true, the quotient is always in this range. Each number above is small enough for the one below with
     * the same weight. */
    limits() {
        const pairs = this.above.parts.map((part, i) => [part, this.below.parts[i]]);
        if (this.above.parts.length !== this.below.parts.length || !pairs.every(([a, b]) => a[0] === b[0])) return [z3.BoolVal(false)];
        // Smaller factors are simpler for the solver.
        const [mine, other] = [BigInt(this.factor) * this.limit.below, this.limit.above], shared = divisor(mine, other);
        const wide = (x, factor) => factor > 1n ? z3.SignExt(32, x).mul(factor) : z3.SignExt(32, x);
        return pairs.flatMap(([[weight, above], [, below]]) => [weight.ge(0), z3.And(above.ge(0), below.ge(0), wide(above, mine / shared).le(wide(below, other / shared)))]);
    }
}

/** A sum of terms or other things, times real factors: pairs of a factor and one of them */
export class Real {
    constructor(parts, start = 0) {
        this.parts = parts.map(([factor, x]) => [Fraction.of(factor), z3.isTerm(x) ? new Plain(x) : x]);
        this.start = Fraction.of(start);
    }

    things() {
        return this.parts.flatMap(([, part]) => part.things());
    }

    terms() {
        return this.parts.flatMap(([, part]) => part.terms());
    }

    meaning(meanings) {
        return this.parts.reduce((sum, [factor, part]) => sum.add(part.meaning(meanings).mul(factor)), new Sum(this.start));
    }

    value(numbers) {
        let at = 0;
        return this.parts.reduce((total, [factor, part]) => total.add(factor.mul(part.value(numbers.slice(at, at += part.terms().length)))), this.start);
    }
}

/** A result which is at most `error` away from a real number after that was limited to a range. If there is another
 * statement `where`, this one is only about inputs for which the result of that is not zero. */
export class Near {
    constructor(result, exact, error, { low = 0, high = 255, where = null } = {}) {
        Object.assign(this, { result, exact, error: Fraction.of(error), low, high, where });
    }

    /** On some ways, what the code has calculated so far is zero, and so is each result. Is that right for all inputs that lead
     * there? Or does this say nothing, because the other result is zero? */
    isNothing(meanings, certain) {
        if (this.where !== null && certain(this.where.result.eq(0))) return true;
        const { result, exact } = this, sum = result.kind === Op.EXTRACT ? result.parts[0] : result, things = exact.things();
        if (this.low > 0 || !exact.start.isZero || !things.every(thing => thing.claims().every(certain)) || !certain(sum.eq(0))) return false;
        meanings.learn(things);
        return exact.parts.every(([, part]) => {
            const { term } = part instanceof Share ? part.above : part;
            // A quotient needs something to divide by. A term has the number of a sum only if that fits.
            if (part instanceof Share && !certain(part.below.isPositive())) return false;
            const thing = part instanceof Share ? part.above : part, fits = !(thing instanceof Weighted) || max(...thing.range(meanings).map(end => end.abs())).lt(2 ** (term.size - 1));
            return fits && term.size === sum.size && Boolean(meanings.of(sum).difference(meanings.of(term))?.isZero);
        });
    }

    /** For all inputs. certain() finds out whether a condition is always true. Limiting two numbers to the same range
     * brings them closer to each other, or leaves them where they are. */
    largestError(meanings, certain) {
        const things = this.exact.things();
        for (const thing of things) {
            if (!thing.claims().every(certain)) throw new Unclear("some weights can be too large");
            if (thing instanceof Share) {
                thing.sure = thing.limits().every(certain);
                if (!this.hides(thing.below, certain) && !certain(thing.below.isPositive())) throw new Unclear("something can be divided by zero");
            }
        }
        meanings.learn(things);
        const found = meanings.of(this.visible(certain), this.low < 0), used = new Set([...found.parts.keys()].flatMap(namesIn));
        for (const [share, unknown] of meanings.shares) {
            if (!things.includes(share) && [...unknown.parts.keys()].some(name => used.has(Number(name)))) throw new Unclear("the result has another quotient");
        }
        const [least, largest] = found.range(), { low, high } = this;
        if (found.cut && !(found.cut[0].le(low) && found.cut[1].ge(high)) || !(low <= least.ceil() && largest.floor() <= high)) {
            throw new Unclear(`the result can be from ${least.toNumber().toFixed(1)} to ${largest.toNumber().toFixed(1)}`);
        }
        const distance = new Sum(found.start, found.parts, { within: found.within }).sub(this.exact.meaning(meanings)).range();
        return max(distance[0].neg(), distance[1]);
    }

    /** The result if the other one is not zero */
    visible(certain) {
        let { result } = this;
        if (this.where === null) return result;
        const other = this.where.result.ne(0);
        while (result.kind === Op.ITE || result.kind === Op.BAND) {
            if (result.kind === Op.BAND) {
                // A mask can clear it only if the other one is zero.
                const rest = result.parts.filter(part => !certain(z3.Implies(other, part.eq(-1))));
                if (rest.length !== 1) break;
                [result] = rest;
                continue;
            }
            const [condition, yes, no] = result.parts;
            if (certain(z3.Implies(other, z3.Not(condition)))) result = no;
            else if (certain(z3.Implies(other, condition))) result = yes;
            else break;
        }
        return result;
    }

    /** Whether the other result is zero if this sum is not positive */
    hides(below, certain) {
        const things = this.where ? this.where.exact.things() : [];
        if (!things.length || !things.every(thing => thing.claims().every(certain))) return false;
        const meanings = new Meaning([], below);
        meanings.learn(things);
        return meanings.of(this.where.result, false).range()[1].floor() === 0n;
    }

    terms() {
        return [this.result, ...this.exact.terms(), ...(this.where === null ? [] : [this.where.result])];
    }

    /** For numbers instead of the terms, in the order of terms() */
    errorFor([result, ...others]) {
        if (this.where !== null && others.pop() === 0n) return NONE;
        if (this.low < 0) result = new Plain(this.result).value([result]);
        return min(max(this.exact.value(others), this.low), this.high).sub(result).abs();
    }
}

/** An input that is a number from 0 to `most` */
export class Limit extends Plain {
    constructor(term, most) {
        super(term);
        this.most = most;
        this.known = [[term, between(0, most)]];
    }

    holds([x]) {
        return x <= this.most;
    }
}

/** Inputs, or products of two of them, which are not all large: the sum of these is at most `most`, without their signs
 * and times a factor each. parts: pairs of a factor and a term */
export class Assumption {
    constructor(parts, most) {
        this.parts = parts.map(([factor, term]) => [Fraction.of(factor), new Plain(term)]);
        this.most = most;
        this.known = this.parts.map(([factor, { term }]) => {
            const name = String(++names);
            groups.set(name, this);
            return [term, new Sum(0, new Map([[name, Fraction.of(most).div(factor)]]))];
        });
    }

    terms() {
        return this.parts.flatMap(([, part]) => part.terms());
    }

    holds(numbers) {
        let at = 0;
        return this.parts.reduce((sum, [factor, part]) => sum.add(factor.mul(part.value(numbers.slice(at, at += part.terms().length))).abs()), NONE).le(this.most);
    }
}
