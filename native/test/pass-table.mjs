// A line such as "    read_runs 2: 4 bytes + 1 pixels + 100" belongs to
// the file above it. The number of the loop distinguishes it from its siblings.
import { stageOfFile } from "../stages.mjs";

export const units = ["bytes", "pixels", "result", "frames", ""];

/** The bound of each loop: a number for each byte, pixel or frame, and one for the start */
export function parseTable(text) {
    const bounds = new Map();
    let file;
    for (const line of text.trimEnd().split("\n")) {
        if (!line.startsWith(" ")) { file = line; continue; }
        const [, name, sum] = line.match(/^ {4}(.+): (.+)$/) ?? [];
        const loop = file + " " + name, bound = units.map(() => 0);
        if (!name || bounds.has(loop)) throw new Error("Invalid or repeated bound: " + line);
        for (const term of sum.split(" + ")) {
            const [number, unit = "", extra] = term.split(" "), i = units.indexOf(unit);
            if (extra !== undefined || i < 0 || bound[i] || !(+number > 0 && Number.isFinite(+number)))
                throw new Error("Invalid bound: " + line);
            bound[i] = +number;
        }
        bounds.set(loop, bound);
    }
    return bounds;
}

/** The same, if it is about exactly these loops. Those in `never` have a reason instead. */
export function readTable(text, loops, never) {
    const bounds = parseTable(text);
    // Check the entire compiled module before the first conversion. A test
    // that never visits a new loop cannot notice its missing bound by counting.
    const missing = [...loops].filter(name => !bounds.has(name) && !never.has(name)), obsolete = [...bounds.keys()].filter(name => !loops.has(name));
    if (missing.length || obsolete.length)
        throw new Error([missing.length && "No bound for " + missing.join(", "), obsolete.length && "Obsolete bound for " + obsolete.join(", ")].filter(Boolean).join(". "));
    for (const [name, reason] of never) {
        if (!reason.trim()) throw new Error("Unexplained exception for " + name);
        if (!loops.has(name) || bounds.has(name)) throw new Error("Obsolete exception for " + name);
    }
    return bounds;
}

/** What a bound allows for a conversion with these numbers of bytes, pixels and frames */
export const mostPasses = (bound, sizes) => sizes.reduce((sum, size, i) => sum + size * bound[i], bound.at(-1));

// What the bound of a loop can depend on: reading doesn't know the result, reducing doesn't know the file, and writing knows nothing of the
// source, except for the color profile that it copies.
const unknown = { read: ["result"], reduce: ["bytes"], write: ["bytes", "pixels"] }, both = /^(checksums|output)\.c |_profile\b/;
const depends = loop => units.slice(0, -1).map(unit => both.test(loop) || !unknown[stageOfFile(loop.split(" ")[0])]?.includes(unit));
const up = n => n && 2 ** Math.ceil(Math.log2(4 * n));

/** The bound of a loop from what it did, a list of [passes, ...sizes]. The old one stays as long as it has room for twice as many passes, because
 *  somebody can have thought about it. Otherwise, this is a guess: the unit and the start that are closest to all of the conversions win. Then both
 *  get four times as large, and a power of two. This finds work that grows faster than the file and its pictures. Small changes don't matter, nor
 *  do loops with less than 65,536 passes, which take about 0.1 ms. */
export function boundFor(loop, runs, old) {
    const known = depends(loop), most = runs.reduce((most, [passes]) => Math.max(most, passes), 0);
    if (old && known.every((is, unit) => is || !old[unit]) && runs.every(([passes, ...sizes]) => 2 * passes <= mostPasses(old, sizes))) return old;
    let best;
    for (let start = 16384; start < 4 * Math.max(most, 16384); start *= 4) for (let unit = 0; unit < units.length - 1; unit++) if (known[unit]) {
        const each = runs.reduce((each, [passes, ...sizes]) => passes > start ? Math.max(each, (passes - start) / sizes[unit]) : each, 0);
        const far = each < Infinity ? runs.reduce((sum, [passes, ...sizes]) => sum + Math.log((start + each * sizes[unit]) / passes), 0) : Infinity;
        if (!best || far < best.far) best = { far, bound: units.slice(0, -1).map((_, i) => i === unit ? up(each) : 0).concat(up(start)) };
    }
    return best.bound;
}
