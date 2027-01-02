// A part of play.mjs, until the package does this itself. It may have no backquotes or backslashes, because it's inside of a text there.
//
// Safari 27 doesn't know relaxed SIMD. Our modules have six of these instructions, and only with operands for which every CPU gives the same result, see
// native/simd.h. So other instructions can take their place while a module is loaded. Results are the same, and only the speed isn't.
// Compilers in older versions of WebKit also make mistakes with vectors. This avoids them.

/** As it's in a module, with 7 bits in each byte */
const number = n => { const bytes = []; for (; n > 127; n >>>= 7) bytes.push(n & 127 | 128); return [...bytes, n]; };
const vector = n => [0xfd, ...number(n)], get = local => [0x20, ...number(local)], set = local => [0x21, ...number(local)];
const VECTOR = 0x7b, INT = 0x7f, NOTHING = [0xfd, 12, ...Array(16).fill(0)], empty = { [INT]: [0x41, 0], [VECTOR]: NOTHING };

// For five of them, there is one that does this for all operands.
const twins = new Map([[0x100, 0x0e], [0x101, 0xf8], [0x102, 0xf9], [0x10a, 0x52], [0x111, 0x82]]);
// The sixth adds products of bytes. This is dot_of_bytes() in native/simd.h, with both operands in locals. It isn't a function of its own, because WebKit up to 26.0 on
// processors of Apple makes wrong pixels when it puts that into the loops that call it.
const DOT = 0x112, by8 = n => [0x41, 8, ...vector(n)], odd = by8(0x8c), even = [...by8(0x8b), ...odd], times = vector(0x95);
const dot = (a, b) => [...set(b), ...set(a), ...get(a), ...even, ...get(b), ...even, ...times, ...get(a), ...odd, ...get(b), ...odd, ...times, ...vector(0x8e)];

// A function that returns the sum of two vectors after such an instruction
const example = Uint8Array.of(0, 97, 115, 109, 1, 0, 0, 0, 1, 5, 1, 0x60, 0, 1, 0x7b, 3, 2, 1, 0, 10, 15, 1, 13, 0, 0x41, 0, 0xfd, 15, 0x41, 0, 0xfd, 15, 0xfd, 0x80, 2, 0x0b);
/** Whether this runtime knows them */
export const knows = () => WebAssembly.validate(example);

/** The same module without them. The given bytes stay as they are. */
export function withoutRelaxed(module) {
    const bytes = new Uint8Array(module), out = [bytes.subarray(0, 8)], types = [], functions = [];
    let at = 8, globals = 0, added, starts, usual;
    const read = () => { let n = 0, b, by = 0; do { b = bytes[at++]; n |= (b & 127) << by; by += 7; } while (b & 128); return n >>> 0; }, skip = n => { while (n--) read(); };
    const list = one => Array.from({ length: read() }, one), byte = () => bytes[at++];
    const size = parts => parts.reduce((sum, part) => sum + part.length, 0), section = (id, ...parts) => out.push([id, ...number(size(parts))], ...parts);
    /** A section with more entries than it had */
    const longer = (id, count, rest, ...more) => section(id, number(count + more.length), rest, ...more);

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
    /** What takes the place of a vector instruction, if anything does */
    function instead(n, operand, local) {
        if (twins.has(n)) return vector(twins.get(n));
        if (n === DOT) return dot(local, local + 1);
        if (n > 0xff) throw new Error("There is nothing else for the instruction " + n);
        // If the second operand of a shuffle comes from a shuffle of one vector, WebKit 26.4 on x86 takes zeros instead. So there is an OR in between, with a value of which the compiler can't know that it's 0.
        if (n === 13 && bytes.subarray(operand, operand + 16).every((lane, _, all) => lane >> 4 === all[0] >> 4)) return [...bytes.subarray(operand - 2, operand + 16), 0x23, ...number(globals + 1), ...vector(0x50)];
    }
    function body(type) {
        const end = read() + at, locals = list(() => [read(), byte()]), parts = [], first = locals.reduce((sum, [n]) => sum + n, type.takes.length);
        parts.push([...number(locals.length + 1), ...locals.flatMap(([n, kind]) => [...number(n), kind]), 2, VECTOR]);
        if (type.takes.includes(VECTOR)) parts.push([0x23, ...number(globals), 0x04, 0x40, ...type.gives.flatMap(kind => empty[kind]), 0x0f, 0x0b]);
        let from = at;
        while (at < end) {
            const start = at, op = byte();
            if (op !== 0xfd) { skipOther(op); continue; }
            const n = read(), operand = at;
            if (n < 0x100) skipVector(n);
            const other = instead(n, operand, first);
            if (other) { parts.push(bytes.subarray(from, start), other); from = at; }
        }
        parts.push(bytes.subarray(from, end));
        return [number(size(parts)), ...parts];
    }
    /* When an instance calls a function for the first time, and it was compiled before for another instance, WebKit 26.4 loses the upper half of each vector that the function gets. So all of these get called once
     * before anything else, and return at once, because the first new global value is 1 then. The second one is always 0. */
    function start() {
        const calls = functions.flatMap((type, i) => type.takes.includes(VECTOR) ? [...type.takes.flatMap(kind => empty[kind]), 0x10, ...number(i), ...type.gives.map(() => 0x1a)] : []);
        const code = [0, 0x41, 1, 0x24, ...number(globals), ...calls, 0x41, 0, 0x24, ...number(globals), ...usual === undefined ? [] : [0x10, ...number(usual)], 0x0b];
        return [...number(code.length), ...code];
    }
    const addGlobals = (count, rest) => { added = true; globals += count; longer(6, count, rest, [INT, 1, 0x41, 0, 0x0b], [VECTOR, 1, ...NOTHING, 0x0b]); };
    while (at < bytes.length) {
        const from = at, id = byte(), end = read() + at;
        // Sections are in the order of their numbers, except that 12 comes before 10.
        if (id > 6 && !added) addGlobals(0, []);
        if (id > 7 && !starts) { starts = true; section(8, number(functions.length)); }
        if (id === 8) { usual = read(); continue; }
        const before = at, count = id === 1 || id === 3 || id === 6 || id === 10 ? read() : 0, rest = bytes.subarray(at, end);
        if (id === 1) {
            while (types.length < count) { at++; types.push({ takes: list(byte), gives: list(byte) }); }
            longer(1, count, rest, [0x60, 0, 0]);
        } else if (id === 3) {
            for (let left = count; left--;) functions.push(types[read()]);
            longer(3, count, rest, number(types.length));
        } else if (id === 6) addGlobals(count, rest);
        else if (id === 10) {
            const imported = functions.length - count, all = functions.slice(imported).flatMap(body);
            section(10, number(count + 1), ...all, start());
        } else {
            if (id === 2) list(() => {
                for (let names = 2; names--;) { const length = read(); at += length; }
                const kind = byte();
                // A function, a table, a memory or a global value
                if (kind === 0) functions.push(types[read()]);
                if (kind === 3) { globals++; at += 2; }
                if (kind === 1) at++;
                if (kind === 1 || kind === 2) skip(1 + (read() & 1));
            });
            at = before;
            out.push(bytes.subarray(from, end));
        }
        at = end;
    }
    return new Blob(out.map(part => part instanceof Uint8Array ? part : Uint8Array.from(part))).arrayBuffer();
}
