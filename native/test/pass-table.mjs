// A line such as "    read_runs 2: 4 bytes + 1 pixels + 100" belongs to
// the file above it. The number of the loop distinguishes it from its siblings.
import { stageOfFile } from "../stages.mjs";

export const units = ["bytes", "pixels", "result", "frames", ""];

/** Loops that no input of passes.mjs reaches, and why */
export const NEVER = new Map([
    ["vp8l.c vp8l_colors copy", "The encoder clears its table after 2^24 pictures. A conversion has at most 1,000 frames."],
    ["jpeg-lanes.h lane_spans 1", "A lane has to join another one behind a restart marker. The C test for JPEG makes this happen with shorter lists."],
    ["webp-animation.c draw_rows copy", "Only the first frame of an animated WebP file inside of an SVG file. SVG files don't come here. test/svg.test.mjs converts one."],
    ["jpeg-repack.c choose_scans", "The scans are chosen with about 4,096 blocks or a single row, whose symbols always fit into the memory for all of them. This is only to be safe."],
    ["jpeg-reader.c jpeg_reader_move copy", "Only files that come in pieces make room for more. native/test/coming.mjs reads some."],
    ["marks.c find_squares copy 3", "A lossy animation has no marks if there is no memory for a copy of its last picture. The C test for hidden squares does without them."],
]);

/** The bound of each loop: a number for each byte, pixel or frame, and one for the start. If nobody knows whether a loop grows, because none of the
 *  inputs from stretch.mjs reach it, its constant bound has a question mark, and `open` here. */
export function parseTable(text) {
    const bounds = new Map();
    let file;
    for (const line of text.trimEnd().split("\n")) {
        if (!line.startsWith(" ")) { file = line; continue; }
        const [, name, sum, open] = line.match(/^ {4}(.+): (.+?)( \?)?$/) ?? [];
        const loop = file + " " + name, bound = units.map(() => 0);
        if (!name || bounds.has(loop)) throw new Error("Invalid or repeated bound: " + line);
        for (const term of sum.split(" + ")) {
            const [number, unit = "", extra] = term.split(" "), i = units.indexOf(unit);
            if (extra !== undefined || i < 0 || bound[i] || !(+number > 0 && Number.isFinite(+number)))
                throw new Error("Invalid bound: " + line);
            bound[i] = +number;
        }
        if (open && bound.slice(0, -1).some(Boolean)) throw new Error("Only a constant bound can be open: " + line);
        if (open) bound.open = true;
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
 *  somebody can have thought about it. Otherwise, this is a guess: the unit and the start that are closest to all of the conversions win, with
 *  another number for each frame if that comes much closer. Then all of them get four times as large, and a power of two. This finds work that
 *  grows faster than the file and its pictures. Small changes don't matter, nor do loops with less than 65,536 passes, which take about 0.1 ms. */
export function boundFor(loop, runs, old) {
    const known = depends(loop), most = runs.reduce((most, [passes]) => Math.max(most, passes), 0);
    if (old && known.every((is, unit) => is || !old[unit]) && runs.every(([passes, ...sizes]) => 2 * passes <= mostPasses(old, sizes))) return old;
    const last = units.indexOf("frames"), each = [0];
    for (let n = 64; n < 2 * most; n *= 4) each.push(n);
    // With a number for each frame, what is left has to be in proportion to one of the others.
    const guess = perFrame => {
        let best;
        for (let start = 16384; start < 4 * Math.max(most, 16384); start *= 4) for (let unit = 0; unit < units.length - 1; unit++) if (known[unit] && !(perFrame && unit === last)) {
            const base = sizes => start + perFrame * (sizes[last] - 1);
            const slope = runs.reduce((slope, [passes, ...sizes]) => passes > base(sizes) ? Math.max(slope, (passes - base(sizes)) / sizes[unit]) : slope, 0);
            const far = slope < Infinity ? runs.reduce((sum, [passes, ...sizes]) => sum + Math.log((base(sizes) + slope * sizes[unit]) / passes), 0) : Infinity;
            if (!best || far < best.far) best = { far, bound: units.slice(0, -1).map((_, i) => i === unit ? up(slope) : i === last ? up(perFrame) : 0).concat(up(start)) };
        }
        return best;
    };
    // Two numbers always come closer than one. They are worth it if that halves the bound for one in a hundred conversions, and for at least
    // one. Most are so small that only the start counts.
    const [one, ...two] = each.map(guess), least = one.far - Math.log(2) * Math.max(1, runs.length / 100);
    const best = two.reduce((best, other) => other.far < Math.min(least, best.far) ? other : best, one);
    if (!(best.far < Infinity)) throw new Error("No bound fits " + loop);
    return best.bound;
}
