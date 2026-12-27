// Does the JPEG writer keep the limits for which native/proofs/Spec/JpegLimits.lean proves that no square loses too much?
// For every quality, color and wave: the same steps, and nothing larger is left out than Lean says.
import { execFileSync } from "node:child_process";

const build = new URL("../../../build/", import.meta.url).pathname, options = { encoding: "utf8", maxBuffer: 1 << 28 };
const [ours, defined] = [execFileSync("node", [build + "readers/jpeg-limits.cjs"], options), execFileSync(build + "native/lake/bin/show", ["--jpeg-limits"], options)]
    .map(text => text.trimEnd().split("\n").map(line => line.split(" ")));
/** An exact fraction, from "3/4" or from two numbers */
const fraction = (a, b = 1) => typeof a === "string" ? a.split("/").concat("1").slice(0, 2).map(BigInt) : [BigInt(a), BigInt(b)];
const compare = ([a, b], [c, d]) => Number(a * d - c * b > 0n) - Number(a * d - c * b < 0n), minus = ([a, b], [c, d]) => [a * d - c * b, b * d];
/** How far a strength of the transform can be from the exact one: jpeg_strengths in native/test/formulas.mjs. Lean allows 0.3 for this and the division. */
const TRANSFORM = 0.21, PRECISE = 0.3;
let wrong = 0, waves = 0, quality, color, least = 0;
const insist = (right, ...text) => {
    if (!right && wrong++ < 5) console.log(`quality ${quality}, ${color === "1" ? "colors" : "brightness"}: ${text.join(" ")}`);
};
for (const [i, a] of ours.entries()) {
    const b = defined[i] ?? [];
    if (b.length === 4) {
        [quality, color] = a;
        insist(a[0] === b[0] && a[1] === b[1] && b.length === 4, "is missing in Lean");
        // Squares behind white and black, which the writer looks at: the sum is times 256, and the mean times 128.
        insist(compare(fraction(+a[2], 256), fraction(b[2])) <= 0, "a square may lose", a[2], "/ 256, but Lean has", b[2]);
        insist(compare(fraction(+a[3], 128), fraction(b[3])) <= 0, "a mean may be off by", a[3], "/ 128, but Lean has", b[3]);
        // Every strength is tried. Its numbers with a fractional part are a tiny bit off.
        least = Math.max(least, +a[4]);
        insist(+a[4] + TRANSFORM < PRECISE - 1e-6, "a level is off by half a step and", a[4]);
        continue;
    }
    const [place, step, bits, ...most] = a.map(Number), unit = fraction(b[4]);
    waves++;
    insist(a[0] === b[0] && a[1] === b[1], "wave", place, "has the step", step, "in C, and", b[1], "in Lean");
    for (const [k, left] of most.entries()) {
        // The first quotient is rounded. So up to half a unit more is left out.
        const real = fraction(2 * left + 1, 2 ** (bits + 1)), limit = fraction(b[2 + k]);
        insist(compare(real, limit) <= 0, "wave", place, "is left out up to", real.join("/"), "steps, but Lean has", b[2 + k]);
        // Lean's limits aren't larger than necessary, either.
        insist(compare(minus(limit, real), [2n * unit[0], unit[1]]) <= 0, "wave", place, "is only left out up to", real.join("/"), "steps, and Lean has", b[2 + k]);
    }
}
console.log(`${waves} waves at 100 qualities, ${wrong} mistakes. The division is precise to ${least}`);
if (wrong || waves !== 100 * 2 * 64 || ours.length !== defined.length) process.exitCode = 1;
