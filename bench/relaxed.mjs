// A part of play.mjs, until the package does this itself. It may have no backquotes or backslashes, because it's inside of a text there.
//
// Safari 27 doesn't know relaxed SIMD. Our modules have six of these instructions, and only with operands for which every CPU gives the same result, see
// native/simd.h. So other instructions can take their place while a module is loaded. Results are the same, and only the speed isn't.

// For five of them, there is one that does this for all operands. Each number has two bytes, also if one would be enough, so everything stays where it is.
const twins = new Map([[0x100, 0x0e], [0x101, 0xf8], [0x102, 0xf9], [0x10a, 0x52], [0x111, 0x82]]);
// The sixth adds products of bytes. It needs several others, so it becomes a call of this function, which comes behind all others: dot_of_bytes() in native/simd.h.
const DOT = 0x112, both = [0x20, 0, 0x41, 8, 0xfd, 0x8b, 1, 0x41, 8, 0xfd, 0x8c, 1], odd = [0x20, 0, 0x41, 8, 0xfd, 0x8c, 1], of = (code, i) => code.with(1, i), times = [0xfd, 0x95, 1];
const dot = [0, ...of(both, 0), ...of(both, 1), ...times, ...of(odd, 0), ...of(odd, 1), ...times, 0xfd, 0x8e, 1, 0x0b], dotType = [0x60, 2, 0x7b, 0x7b, 1, 0x7b];

// A function that returns the sum of two vectors after such an instruction
const example = Uint8Array.of(0, 97, 115, 109, 1, 0, 0, 0, 1, 5, 1, 0x60, 0, 1, 0x7b, 3, 2, 1, 0, 10, 15, 1, 13, 0, 0x41, 0, 0xfd, 15, 0x41, 0, 0xfd, 15, 0xfd, 0x80, 2, 0x0b);
/** Whether this runtime knows them */
export const knows = () => WebAssembly.validate(example);

const number = n => { const bytes = []; for (; n > 127; n >>>= 7) bytes.push(n & 127 | 128); return [...bytes, n]; };

/** The same module without them. The bytes stay as they are. */
export function withoutRelaxed(module) {
    const bytes = module.slice(), sections = [];
    let at = 8, functions = 0, type;
    const read = () => { let n = 0, b, by = 0; do { b = bytes[at++]; n |= (b & 127) << by; by += 7; } while (b & 128); return n >>> 0; }, skip = n => { while (n--) read(); };
    // What follows on the number of a vector instruction: a place in memory, a lane, or 16 bytes
    function skipVector(n) {
        if (n < 12 || (n > 83 && n < 94)) skip(2);
        if (n === 12 || n === 13) at += 16;
        if ((n > 20 && n < 35) || (n > 83 && n < 92)) at++;
    }
    function skipOther(op) {
        if (op === 0xfc) { const n = read(); skip(n < 8 ? 0 : n === 9 || n === 11 || n === 13 || n > 14 ? 1 : 2); }
        else if (op === 0x0e || op === 0x1c) skip(read() + (op === 0x0e));
        else if (op === 0x11 || (op > 0x27 && op < 0x3f)) skip(2);
        else if (op === 0x43) at += 4;
        else if (op === 0x44) at += 8;
        else if ((op > 1 && op < 5) || op === 0x0c || op === 0x0d || op === 0x10 || (op > 0x1f && op < 0x27) || (op > 0x3e && op < 0x43) || op === 0xd0 || op === 0xd2) skip(1);
    }
    function change(end) {
        while (at < end) {
            const op = bytes[at++];
            if (op !== 0xfd) { skipOther(op); continue; }
            const from = at, n = read(), twin = twins.get(n);
            if (n < 0x100) skipVector(n);
            else if (twin) bytes.set([twin & 127 | 128, twin >> 7], from);
            else if (n === DOT) bytes.set([0x10, functions & 127 | 128, functions >> 7], from - 1);
            else throw new Error("There is nothing else for the instruction " + n);
        }
    }
    while (at < bytes.length) {
        const from = at, id = bytes[at++], size = read(), end = at + size;
        let more;
        if (id === 1) { type = read(); more = [type + 1, dotType]; }
        if (id === 2) for (let left = read(); left--;) {
            for (let names = 2; names--;) { const length = read(); at += length; }
            const kind = bytes[at++];
            // A function, a table, a memory or a global value
            if (kind === 0) functions++;
            if (kind === 0 || kind === 1 || kind === 3) read();
            if (kind === 3) at++;
            if (kind === 1 || kind === 2) skip(1 + (read() & 1));
        }
        if (id === 3) { const n = read(); functions += n; more = [n + 1, number(type)]; }
        if (id === 10) { const n = read(), start = at; for (let left = n; left--;) { const size = read(), stop = at + size; for (let k = read(); k--; at++) read(); change(stop); } at = start; more = [n + 1, [dot.length, ...dot]]; }
        if (more) {
            const count = number(more[0]), rest = bytes.subarray(at, end);
            sections.push([id, ...number(count.length + rest.length + more[1].length), ...count], rest, more[1]);
        } else sections.push(bytes.subarray(from, end));
        at = end;
    }
    return new Blob([bytes.subarray(0, 8), ...sections.map(part => part instanceof Uint8Array ? part : Uint8Array.from(part))]).arrayBuffer();
}
