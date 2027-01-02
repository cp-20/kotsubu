// Which formats there are in this program. What runs somewhere else, such as an object of Cloudflare, runs the same program, so it finds the same ones here. Each job says by
// their name which ones it means. So it doesn't matter how many a program has, and in which order they came.
import { KotsubuError } from "../errors.mjs";

const all = new Map();
const words = ({ reads = [], writes = [] }) => [...[reads].flat().map(format => "<" + format), ...[writes].flat().map(format => ">" + format)];

/** A name that is the same for the same parts, in any order */
export const nameOf = parts => [...new Set(parts.flatMap(words))].sort().join(" ");

/** Those of `parts` that are in such a name, for a place that has all of them */
export const named = (name, parts) => { const some = new Set(name.split(" ")); return parts.filter(part => words(part).every(word => some.has(word))); };

/** `make` gives the functions for these parts. Nobody calls it before somebody needs them. */
export function offer(parts, make) {
    const name = nameOf(parts);
    let made;
    if (!all.has(name)) all.set(name, { parts, get functions() { return made ??= make(parts); } });
    return name;
}

/** The parts with this name, and their functions */
export function offered(name) {
    const found = all.get(name);
    if (found) return found;
    throw new KotsubuError("INVALID_OPTIONS", "Call new Kotsubu(…) with these formats at the top level of the main module, and not inside of a function.");
}
