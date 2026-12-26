// Random numbers for the proofs, which are the same each time after seed() with the same text
import { createHash } from "node:crypto";

let a, b, c, count;

export function seed(text) {
    const start = createHash("sha256").update(text).digest();
    [a, b, c, count] = [0, 4, 8, 12].map(at => start.readInt32LE(at));
}
seed("");

// 32 bits. This is the generator sfc32.
function next() {
    const sum = (a + b | 0) + count | 0;
    count = count + 1 | 0;
    a = b ^ b >>> 9;
    b = c + (c << 3) | 0;
    c = (c << 21 | c >>> 11) + sum | 0;
    return sum >>> 0;
}

/** A number from 0 on that is less than n */
export const some = n => Math.floor(next() / 2 ** 32 * n);
/** A number from the first to the last one */
export const between = (first, last) => first + some(last - first + 1);
export const one = list => list[some(list.length)];
export const often = percent => some(100) < percent;
/** Any number between two others, with a fraction */
export const real = (low, high) => low + next() / 2 ** 32 * (high - low);

/** A BigInt with so many bits */
export function bits(size) {
    let x = 0n;
    for (let i = 0; i < size; i += 32) x = x << 32n | BigInt(next());
    return BigInt.asUintN(size, x);
}

/** The same BigInt for the same text, whatever came before. It has up to 256 bits. */
export const bitsFor = (text, size) => BigInt.asUintN(size, BigInt(`0x${createHash("sha256").update(text).digest("hex")}`));
