// Does the JPEG writer keep the limits for which native/proofs/Spec/JpegLimits.lean proves that no square loses too much?
// For every quality, color and wave: the same steps, and nothing larger is left out than Lean says.
import { execFileSync } from "node:child_process";
import { ACROSS, DOWN, strengthError } from "../jpeg-errors.mjs";

const build = new URL("../../../build/", import.meta.url).pathname, options = { encoding: "utf8", maxBuffer: 1 << 28 };
const [ours, all] = [execFileSync("node", [build + "readers/jpeg-limits.cjs"], options), execFileSync(build + "native/lake/bin/show", ["--jpeg-limits"], options)]
    .map(text => text.trimEnd().split("\n").map(line => line.split(" ")));
// The first lines have the waves of T.81, and how much larger and how precise a strength is.
const isExtra = line => ["waves", "strength"].includes(line[0]), defined = all.filter(line => !isExtra(line)), extra = all.filter(isExtra);
/** An exact fraction, from "3/4" or from two numbers */
const fraction = (a, b = 1) => typeof a === "string" ? a.split("/").concat("1").slice(0, 2).map(BigInt) : [BigInt(a), BigInt(b)];
const compare = ([a, b], [c, d]) => Number(a * d - c * b > 0n) - Number(a * d - c * b < 0n), minus = ([a, b], [c, d]) => [a * d - c * b, b * d];
/** What Lean allows for a strength: for the transform and the division */
const PRECISE = 0.3, places = Array.from({ length: 64 }, (_, i) => [i % 8, i >> 3]), transform = Math.max(...places.map(([u, v]) => strengthError(u, v)));
let wrong = 0, waves = 0, quality, color, least = 0, wave = 0, square = 0, taken = [0, 0];
const insist = (right, ...text) => {
    if (!right && wrong++ < 5) console.log(`quality ${quality}, ${color === "1" ? "colors" : "brightness"}: ${text.join(" ")}`);
};
const near = (a, b, apart) => { const [x, y] = fraction(b); return Math.abs(a - Number(x * 2n ** 80n / y) / 2 ** 80) < apart; };
for (const [k, line] of extra.entries()) {
    // The proofs for the compiled code have 0.000001 less for each strength, because the waves are rounded here and there.
    const cosines = Array.from({ length: 8 }, (_, i) => k ? Math.cos((2 * i + 1) * k * Math.PI / 16) / 2 : Math.sqrt(1 / 8)), [u, v] = [(k - 8) % 8, k - 8 >> 3];
    const right = k < 8 ? line.slice(1).every((x, i) => near(cosines[i], x, 1e-14)) : near(ACROSS[u] * DOWN[v], line[1], 1e-12) && near(strengthError(u, v), line[2], 1e-12);
    insist(right && line.length === (k < 8 ? 9 : 3), "line", k, "of the waves and strengths is wrong");
}
insist(extra.length === 72, "there are", extra.length, "lines about waves and strengths");
for (const [i, a] of ours.entries()) {
    const b = defined[i] ?? [];
    if (a[0] === "tables" || a[0] === "check") {
        insist(a.join(" ") === b.join(" "), a.join(" "), "are the numbers in C, and", b.join(" "), "in Lean");
        continue;
    }
    if (b.length === 4) {
        [quality, color] = a;
        insist(a[0] === b[0] && a[1] === b[1] && b.length === 4, "is missing in Lean");
        // Squares behind white and black, which the writer looks at: the sum is times 256, and the mean times 128.
        insist(compare(fraction(+a[2], 256), fraction(b[2])) <= 0, "a square may lose", a[2], "/ 256, but Lean has", b[2]);
        insist(compare(fraction(+a[3], 128), fraction(b[3])) <= 0, "a mean may be off by", a[3], "/ 128, but Lean has", b[3]);
        // Every strength is tried. Its numbers with a fractional part are a tiny bit off.
        least = Math.max(least, +a[4]);
        insist(+a[4] + transform < PRECISE - 1e-6, "a level is off by half a step and", a[4]);
        wave = Math.max(wave, +a[5]);
        insist(+a[6] <= 1, "square_stays() takes a square that loses", a[6], "of the limits");
        square = Math.max(square, +a[6]);
        taken = taken.map((n, i) => n + +a[7 + i]);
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
// square_stays() subtracts two waves, and compares the result with a third one, which has the same error as the first one. The part
// behind white and black comes from eight times its values, but it's rounded once more. It's at most 8 * 15.
const off = places.map(([u, v]) => 2 * strengthError(u, v) + wave + strengthError(u, v) / 8 + 0.5 / (ACROSS[u] * DOWN[v]) + 0.036);
const stays = Math.sqrt(off.reduce((sum, x) => sum + x * x, 0) / 64);
insist(stays < 0.45, "a square that goes behind white or black is only precise to", stays);
insist(strengthError(0, 0) * 9 / 8 + 0.5 / 32 + wave + 0.036 < 0.3, "its mean isn't precise enough");
console.log(`${waves} waves at 100 qualities, ${wrong} mistakes. The division is precise to ${least}, a wave to ${wave}, and a square to ${stays.toFixed(4)}.
${taken[0]} made squares with samples behind white and black were taken, ${taken[1]} of them only between both ways. The worst one needs ${square} of the limits.`);
if (taken[0] < 1e5) wrong++;
if (wrong || waves !== 100 * 2 * 64 || ours.length !== defined.length) process.exitCode = 1;
