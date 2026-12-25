// How much room can the second tables of zlib-reader.c need? This goes through all complete codes. For each codeword that
// is too long for the first table, a second one belongs to its first bits. It has the bits of the shortest one, and one
// more until all codewords with this start fit.
import { readFileSync } from "node:fs";

const MAX_BITS = 15;

/** The largest sum of all second tables, for codes with up to so many symbols */
export function room(symbols, first) {
    const known = new Map();
    /** With this many starts of codewords that have `size` bits and aren't used yet, and free places in the last table */
    function most(size, starts, free, left) {
        if (!starts) return free ? -Infinity : 0;
        const key = ((size * 1024 + starts) * 1024 + free) * 1024 + left;
        if (known.has(key)) return known.get(key);
        const table = 1 << size - first;
        let best = -Infinity, added = 0;
        for (let used = 0; ; used++) {
            // The others get at least one more bit. Then the last table doubles, if it isn't full.
            const rest = 2 * (starts - used);
            if (rest <= left - used && (size < MAX_BITS || !rest))
                best = Math.max(best, added + (free ? table : 0) + most(size + 1, rest, 2 * free, left - used));
            if (used === starts || used === left) break;
            if (!free) {
                added += table;
                free = table;
            }
            free--;
        }
        known.set(key, best);
        return best;
    }
    // The first table is full, except for this many starts. The fewest symbols that fill the rest are one for each bit of
    // their number.
    let best = 0;
    for (let starts = 1; 2 * starts <= symbols; starts++) {
        const used = ((1 << first) - starts).toString(2).replaceAll("0", "").length;
        best = Math.max(best, most(first + 1, 2 * starts, 0, symbols - used));
    }
    return best;
}

if (import.meta.main) {
    const source = readFileSync(new URL("../zlib-reader.c", import.meta.url), "utf8"), value = name => Number(source.match(new RegExp(`\\b${name} = (\\d+)`))[1]);
    for (const [name, symbols, first] of [["LITLEN_ROOM", 288, value("TOKEN_BITS")], ["DISTANCE_ROOM", 32, value("DISTANCE_BITS")]]) {
        const needed = room(symbols, first), there = value(name);
        console.log(`${name}: codes with up to ${symbols} symbols need up to ${needed} entries, and there are ${there}`);
        if (needed > there) process.exitCode = 1;
    }
}
