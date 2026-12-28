// Exact fractions, for definitions with real numbers. Their numerators and denominators are BigInts of any size.

const LARGE = 1n << 256n;

const abs = x => x < 0n ? -x : x;

/** The largest common divisor */
export function divisor(a, b) {
    while (b) [a, b] = [b, a % b];
    return a;
}

/** The largest whole number up to a / b, for a positive b */
export const floorDiv = (a, b) => a / b - (a % b < 0n ? 1n : 0n);

/** The largest whole number whose square is not larger */
export function squareRoot(x) {
    if (x < 2n) return x;
    let guess = 1n << BigInt(x.toString(2).length + 1 >> 1);
    for (;;) {
        const next = guess + x / guess >> 1n;
        if (next >= guess) return guess;
        guess = next;
    }
}

const view = new DataView(new ArrayBuffer(8));

// The exact value of a double
function exact(x) {
    if (Number.isSafeInteger(x)) return new Fraction(BigInt(x));
    if (!Number.isFinite(x)) {
        if (Number.isNaN(x)) throw new RangeError("this is no number");
        return x > 0 ? Fraction.INFINITY : Fraction.INFINITY.neg();
    }
    view.setFloat64(0, x);
    const bits = view.getBigUint64(0), power = Number(bits >> 52n & 2047n);
    const size = (bits & (1n << 52n) - 1n | (power ? 1n << 52n : 0n)) * (x < 0 ? -1n : 1n), places = 1075 - (power || 1);
    return places > 0 ? new Fraction(size, 1n << BigInt(places)) : new Fraction(size << BigInt(-places));
}

export class Fraction {
    /** With a denominator of 0, this is larger than all numbers, or less if the numerator is negative. */
    static INFINITY = new Fraction(1n, 0n);

    constructor(above, below = 1n) {
        // Equal fractions can have different numbers here. That's faster than to look for common factors each time.
        if (below > LARGE) {
            const shared = divisor(abs(above), below);
            above /= shared;
            below /= shared;
        }
        this.above = above;
        this.below = below;
    }

    /** From a number, whose exact value counts, a BigInt, or a text such as "0.299" */
    static of(x, below) {
        if (below !== undefined) return Fraction.of(x).div(below);
        if (x instanceof Fraction) return x;
        if (typeof x === "bigint") return new Fraction(x);
        if (typeof x === "number") return exact(x);
        const [, whole, rest = ""] = /^(-?\d+)(?:\.(\d+))?$/.exec(x);
        return new Fraction(BigInt(whole + rest), 10n ** BigInt(rest.length));
    }

    static min(...all) { return all.map(x => Fraction.of(x)).reduce((a, b) => b.lt(a) ? b : a); }
    static max(...all) { return all.map(x => Fraction.of(x)).reduce((a, b) => b.gt(a) ? b : a); }

    add(other) {
        const { above, below } = Fraction.of(other);
        return below === this.below ? new Fraction(this.above + above, below) : new Fraction(this.above * below + above * this.below, this.below * below);
    }

    neg() { return new Fraction(-this.above, this.below); }
    sub(other) { return this.add(Fraction.of(other).neg()); }
    abs() { return this.above < 0n ? this.neg() : this; }

    mul(other) {
        const { above, below } = Fraction.of(other);
        return new Fraction(this.above * above, this.below * below);
    }

    div(other) {
        const { above, below } = Fraction.of(other);
        if (!above) throw new RangeError("nothing can be divided by zero");
        return above < 0n ? new Fraction(-this.above * below, this.below * -above) : new Fraction(this.above * below, this.below * above);
    }

    /** Less than 0 if this is less than the other one, 0 if both are equal, or more than 0 */
    compare(other) {
        const { above, below } = Fraction.of(other);
        const difference = this.below || below ? this.above * below - above * this.below : this.above - above;
        return difference < 0n ? -1 : difference > 0n ? 1 : 0;
    }

    lt(other) { return this.compare(other) < 0; }
    le(other) { return this.compare(other) <= 0; }
    gt(other) { return this.compare(other) > 0; }
    ge(other) { return this.compare(other) >= 0; }
    eq(other) { return this.compare(other) === 0; }

    get isFinite() { return this.below !== 0n; }
    get isZero() { return this.above === 0n; }

    /** Whole numbers next to it, as BigInts */
    floor() { return floorDiv(this.above, this.below); }
    ceil() { return -floorDiv(-this.above, this.below); }
    round() { return floorDiv(2n * this.above + this.below, 2n * this.below); }

    toNumber() {
        // Neither of both parts may be too large for a double.
        const extra = Math.max(this.above.toString(2).length, this.below.toString(2).length) - 1000;
        if (extra <= 0) return Number(this.above) / Number(this.below);
        return Number(this.above >> BigInt(extra)) / Number(this.below >> BigInt(extra));
    }
}
