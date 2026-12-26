// enough.mjs: is there room for the tables of every prefix code? The program enough.c of zlib answers the same question.
//
// A table has an entry for each value of the first bits. All codewords that are longer and begin with the same first bits are a
// group. It has a table of its own behind that, for as many more bits as its longest codeword has. The code is canonical, so the
// lengths of the codewords never become shorter from one group to the next.
//
// The largest size over all complete codes is calculated here in two ways, and compared with the constants in our readers.
import { readFileSync } from "node:fs";
import { join } from "node:path";

const LONGEST = 15, NEVER = -Infinity;

/** The walk: from the shortest codewords to the longest ones, place one more codeword or go on to the next length. It looks at
 * each complete code of up to so many symbols. Calls for the same first bits share what they know. */
function walker(first) {
    const known = Array.from({ length: LONGEST + 1 }, () => new Map());
    // `open` places in the current group, or anywhere among short codewords, could be codewords with `length` bits. `groups`
    // others have none yet. Returns how large the tables of all these groups can be, with so many symbols.
    function best(length, open, groups, symbols) {
        if (!open && !groups) return 0;
        if (open + groups > symbols) return NEVER;
        const key = (open * 1024 + groups) * 1024 + symbols, found = known[length].get(key);
        if (found !== undefined) return found;
        let result = NEVER;
        if (length <= first) {
            if (open) result = best(length, open - 1, 0, symbols - 1);
            result = Math.max(result, length < first ? best(length + 1, 2 * open, 0, symbols) : best(length + 1, 0, open, symbols));
        } else {
            const size = 2 ** (length - first), [left, others] = open ? [open - 1, groups] : [size - 1, groups - 1];
            result = best(length, left, others, symbols - 1) + (left ? 0 : size);
            if (length < LONGEST) result = Math.max(result, best(length + 1, 2 * open, groups, symbols));
        }
        known[length].set(key, result);
        return result;
    }
    return symbols => 2 ** first + best(1, 2, 0, symbols);
}
const walkers = new Map();
function walk(symbols, first) {
    if (!walkers.has(first)) walkers.set(first, walker(first));
    return walkers.get(first)(symbols);
}

/** The same without looking at each code. If the group before ends with codewords of `least` bits more than the first ones, all
 * those of the next group have as many or more. So it has at least 2^least codewords, and one more for each bit that its longest
 * ones have in addition: only one of the places has to go on. The short codewords fill the rest of the first table, with one for
 * each bit of the number of its entries. */
function calculate(symbols, first) {
    const most = LONGEST - first, width = symbols + 1, codewords = n => n ? n % 2 + codewords(n >> 1) : 0;
    // sizes[least * width + used]: of all groups so far, whose last one ends with `least`
    let sizes = new Float64Array((most + 1) * width).fill(NEVER), result = 0;
    sizes[0] = 0;
    for (let groups = 1; groups <= 2 ** first; groups++) {
        const next = new Float64Array(sizes.length).fill(NEVER);
        for (let least = 0; least <= most; least++)
            for (let used = 0; used < width; used++) {
                const size = sizes[least * width + used];
                if (size === NEVER) continue;
                for (let end = Math.max(least, 1); end <= most; end++) {
                    const now = used + 2 ** least + end - least;
                    if (now < width) next[end * width + now] = Math.max(next[end * width + now], size + 2 ** end);
                }
            }
        sizes = next;
        const others = codewords(2 ** first - groups);
        for (let end = 1; end <= most; end++)
            for (let used = 0; used + others < width; used++) result = Math.max(result, sizes[end * width + used]);
    }
    return 2 ** first + result;
}

/** A constant in a file of C code */
function constant(file, name) {
    const value = readFileSync(join(import.meta.dirname, "..", file), "utf8").match(new RegExp(`\\b${name} = (\\d+)\\b`))?.[1];
    if (!value) throw new Error(`${file} has no number for ${name}`);
    return Number(value);
}

let wrong = false;
function check(good, text) {
    if (!good) wrong = true;
    console.log(`${good ? "" : "WRONG: "}${text}`);
}

// zlib's own numbers, from inftrees.h
for (const [symbols, first, size] of [[286, 9, 852], [30, 6, 592]])
    check(walk(symbols, first) === size && calculate(symbols, first) === size, `${symbols} symbols and ${first} first bits: ${size}, as in zlib`);
let same = 0;
for (let first = 1; first <= 11; first++)
    for (let symbols = 2; symbols <= 48; symbols++) {
        const [a, b] = [walk, calculate].map(f => f(symbols, first));
        // Fewer symbols than groups with the smallest table can't have any second table.
        if (a === b || a === NEVER) same++;
        else check(false, `${symbols} symbols and ${first} first bits: ${a} or ${b}`);
    }
console.log(`Both ways agree for ${same} small alphabets.`);

const WEBP = "vp8l-codes.h", DEFLATE = "zlib-reader.c", webp = constant(WEBP, "FIRST_BITS"), green = constant(WEBP, "GREEN_ROOM");
const tables = [
    ["lossless WebP, a color", 256, webp, constant(WEBP, "COLOR_ROOM")],
    ["lossless WebP, distances", 40, webp, constant(WEBP, "DISTANCE_ROOM")],
    ["lossless WebP, green and lengths", 280, webp, green],
    ...Array.from({ length: 11 }, (_, i) => [`lossless WebP, green with a cache of ${2 << i} colors`, 280 + (2 << i), webp, green + (2 << i)]),
    // These readers have the second tables in a place of their own.
    ["deflate, literals and lengths", 286, constant(DEFLATE, "TOKEN_BITS"), 2 ** constant(DEFLATE, "TOKEN_BITS") + constant(DEFLATE, "LITLEN_ROOM")],
    ["deflate, distances", 32, constant(DEFLATE, "DISTANCE_BITS"), 2 ** constant(DEFLATE, "DISTANCE_BITS") + constant(DEFLATE, "DISTANCE_ROOM")],
];
for (const [name, symbols, first, room] of tables) {
    const size = calculate(symbols, first), walked = symbols <= 300 ? walk(symbols, first) : size;
    check(size <= room && walked === size, `${name}: ${symbols} symbols need up to ${size} entries, there is room for ${room}${walked === size ? "" : `, but the walk says ${walked}`}`);
}
process.exitCode = wrong ? 1 : 0;
