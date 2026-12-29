// JPEG files byte by byte (ITU-T T.81), also those that no encoder writes
import { chanceFor, many } from "../sources.mjs";

export const random = chanceFor(1992);
const { some, one, between, often, noise } = random;

// Figure A.6: the levels of a square in the order of a file. Every second diagonal goes up.
const order = i => (i >> 3) + (i & 7), up = i => order(i) % 2 ? i >> 3 : i & 7;
export const zigzag = many(64, i => i).sort((a, b) => order(a) - order(b) || up(a) - up(b));
// A.3.3: what the waves of 8 levels add to 8 samples
const waves = many(8, x => many(8, k => Math.cos((2 * x + 1) * k * Math.PI / 16) / 2 * (k ? 1 : Math.SQRT1_2)));

// The samples of a square from its 64 strengths, both in rows, and the way back
const twice = (values, weight) => {
    const across = many(64, i => many(8, k => weight(i & 7, k) * values[(i & 56) + k]).reduce((a, b) => a + b));
    return many(64, i => many(8, k => weight(i >> 3, k) * across[8 * k + (i & 7)]).reduce((a, b) => a + b));
};
export const samplesOf = strengths => twice(strengths, (x, k) => waves[x][k]);
const strengthsOf = samples => twice(samples, (k, x) => waves[x][k]);

/* ---- Segments (annex B) ---- */

// Bytes from numbers, lists of them, texts and other bytes
export const bytes = (...list) => Buffer.concat(list.flat().map(part => typeof part === "number" ? Buffer.of(part) : Buffer.from(part, "latin1")));
const u16 = n => [n >> 8, n & 255];
export const segment = (marker, ...data) => {
    const all = bytes(...data);
    return bytes(0xff, marker, u16(all.length + 2), all);
};

// Steps in rows. They have one or two bytes.
export const stepsSegment = (number, steps, wide = false) => segment(0xdb, wide << 4 | number, zigzag.flatMap(i => wide ? u16(steps[i]) : steps[i]));
const frameHeader = ({ w, h, bits, parts }, process) => segment(0xc0 + process, bits, u16(h), u16(w), parts.length,
    parts.flatMap(p => [p.name, p.across << 4 | p.down, p.table]));
const codesSegment = (kind, number, { counts, values }) => segment(0xc4, kind << 4 | number, counts, values);
const intervalSegment = interval => segment(0xdd, u16(interval));

export const jfif = segment(0xe0, "JFIF\0", [1, 1, 0, 0, 1, 0, 1, 0, 0]);
export const adobe = (transform, size = 12) => segment(0xee, bytes("Adobe\0d", [0, 0, 0, 0, transform], "more").subarray(0, size));

// APP1 with a TIFF file that only has the orientation
export function exif(orientation, { big = true, tag = 274, kind = 3, name = "Exif\0\0" } = {}) {
    const n = (size, ...values) => values.flatMap(value => {
        const digits = many(size, i => value >> 8 * i & 255);
        return big ? digits.reverse() : digits;
    });
    return segment(0xe1, name, big ? "MM" : "II", n(2, 42), n(4, 8), n(2, 1, tag, kind), n(4, 1), n(2, orientation), Buffer.alloc(6));
}

// APP2 for these parts of a profile. Their numbers begin with 1.
export function icc(profile, numbers, count, name = "ICC_PROFILE\0") {
    const size = Math.ceil(profile.length / count);
    return Buffer.concat(numbers.map(n => segment(0xe2, name, n, count, profile.subarray(Math.max(0, n - 1) * size, n * size))));
}

/* ---- Codes (annex C, F.1.2 and G.1.2) ----
 *
 * Bits are texts of 0 and 1. */

const binary = (value, count) => count ? value.toString(2).padStart(count, "0") : "";

// The bits for each value (Figures C.1 and C.2)
function codesOf({ counts, values }) {
    const found = new Map();
    let code = 0, next = 0;
    counts.forEach((count, i) => {
        for (let n = 0; n < count; n++) found.set(values[next++], binary(code++, i + 1));
        code *= 2;
    });
    return found;
}

// A code: a tree that gets branches at random places, or more often at its deepest one
function randomCode(used) {
    const lengths = [1, 1], deep = one([0, 50]), values = [...used];
    while (lengths.length <= values.length) {
        const at = often(deep) ? lengths.length - 1 : some(lengths.length);
        if (lengths[at] < 16) lengths.push(++lengths[at]);
    }
    // The last of the longest codes only has ones, and isn't used.
    lengths.splice(lengths.indexOf(Math.max(...lengths)), 1);
    for (let i = values.length - 1; i > 0; i--) {
        const j = some(i + 1);
        [values[i], values[j]] = [values[j], values[i]];
    }
    return { counts: many(16, i => lengths.filter(length => length === i + 1).length), values };
}

// How many bits a level has, and these bits (F.1.2.1)
function bitsOf(level) {
    const n = 32 - Math.clz32(Math.abs(level));
    return [n, binary(level > 0 ? level : level + (1 << n) - 1, n)];
}

// EOBn for so many squares, and bits for their other levels
function endCode(squares, bits = "") {
    const n = 31 - Math.clz32(squares);
    return [n << 4, binary(squares - (1 << n), n) + bits];
}

// The codes of the levels first to last in their first scan: [value, bits behind it]
function* firstCodes(squares, { first, last, low }, breaks) {
    let ended = 0;
    for (const square of squares) {
        let zeros = 0;
        for (let k = first; k <= last; k++) {
            const size = Math.abs(square[k]) >> low;
            if (!size) {
                zeros++;
                continue;
            }
            if (ended) yield endCode(ended);
            ended = 0;
            for (; zeros > 15; zeros -= 16) yield [0xf0, ""];
            const [n, bits] = bitsOf(square[k] > 0 ? size : -size);
            yield [zeros << 4 | n, bits];
            zeros = 0;
        }
        if (zeros && ++ended && breaks()) {
            yield endCode(ended);
            ended = 0;
        }
    }
    if (ended) yield endCode(ended);
}

// The same for one more bit (Figure G.7)
function* laterCodes(squares, { first, last, low }, breaks) {
    let ended = 0, waiting = "";
    const flush = function* () {
        if (ended) yield endCode(ended, waiting);
        ended = 0;
        waiting = "";
    };
    for (const square of squares) {
        let end = last, zeros = 0, bits = "";
        while (end >= first && Math.abs(square[end]) >> low !== 1) end--;
        for (let k = first; k <= last; k++) {
            const size = Math.abs(square[k]) >> low;
            if (!size) {
                zeros++;
                continue;
            }
            for (; zeros > 15 && k <= end; zeros -= 16) {
                yield* flush();
                yield [0xf0, bits];
                bits = "";
            }
            if (size > 1) bits += size & 1;
            else {
                yield* flush();
                yield [zeros << 4 | 1, (square[k] > 0 ? "1" : "0") + bits];
                zeros = 0;
                bits = "";
            }
        }
        if (zeros || bits) {
            ended++;
            waiting += bits;
            if (breaks()) yield* flush();
        }
    }
    yield* flush();
}

function codedBytes(bits, fill = "1") {
    const text = bits.padEnd(Math.ceil(bits.length / 8) * 8, fill), out = [];
    for (let i = 0; i < text.length; i += 8) {
        const byte = parseInt(text.slice(i, i + 8), 2);
        out.push(byte);
        if (byte === 255) out.push(0);
    }
    return Buffer.from(out);
}

/* ---- Pictures and scans (annexes A.2, F and G) ----
 *
 * A picture has a size and parts, which are its components: { name, across, down, table }. The levels of a part are a list of
 * squares in the order of rows, also those that only complete the last MCUs. A square has 64 levels in the order of a file. */

const largest = ({ parts }) => [Math.max(...parts.map(p => p.across)), Math.max(...parts.map(p => p.down))];

// The columns and rows of squares with something of the picture
export function sizeOf(picture, p) {
    const [across, down] = largest(picture);
    return [Math.ceil(Math.ceil(picture.w * p.across / across) / 8), Math.ceil(Math.ceil(picture.h * p.down / down) / 8)];
}

// The same for whole MCUs
function fullSize(picture, p) {
    const [across, down] = largest(picture);
    return [Math.ceil(picture.w / 8 / across) * p.across, Math.ceil(picture.h / 8 / down) * p.down];
}

// The squares of each MCU: [number in the scan, levels]
function units(picture, numbers) {
    const list = numbers.map(n => picture.parts[n]), square = (p, x, y) => p.levels[fullSize(picture, p)[0] * y + x];
    if (numbers.length === 1) {
        const [columns, rows] = sizeOf(picture, list[0]);
        return many(columns * rows, i => [[0, square(list[0], i % columns, Math.floor(i / columns))]]);
    }
    const [across, down] = largest(picture), columns = Math.ceil(picture.w / 8 / across), rows = Math.ceil(picture.h / 8 / down);
    return many(columns * rows, i => list.flatMap((p, n) => many(p.across * p.down, j =>
        [n, square(p, i % columns * p.across + j % p.across, Math.floor(i / columns) * p.down + Math.floor(j / p.across))])));
}

// The codes of a restart interval: [class (0 for first levels) and number in the scan, value, bits], or only bits
function scanCodes(scan, units) {
    const before = [0, 0, 0, 0], codes = [], squares = units.flat();
    if (scan.first) return [...(scan.high ? laterCodes : firstCodes)(squares.map(([, square]) => square), scan, () => often(20))].map(code => ["1,0", ...code]);
    for (const [n, square] of squares) {
        const level = square[0] >> scan.low;
        if (scan.high) codes.push([null, 0, String(level & 1)]);
        else {
            codes.push([`0,${n}`, ...bitsOf(level - before[n])]);
            before[n] = level;
            if (scan.last) for (const code of firstCodes([square], { ...scan, first: 1 }, () => true)) codes.push([`1,${n}`, ...code]);
        }
    }
    return codes;
}

// DHT, SOS and the data. The codes are random, and their numbers are below `numbers`.
function writeScan(picture, scan, { interval = 0, numbers = 4, fill = "1" } = {}) {
    const all = units(picture, scan.parts), size = interval || all.length;
    const pieces = many(Math.ceil(all.length / size), i => scanCodes(scan, all.slice(size * i, size * (i + 1))));
    // Encoders write number 0 for codes that the scan doesn't need.
    const chosen = new Map(), used = new Map();
    for (const [key, value] of pieces.flat()) {
        if (!key) continue;
        if (!chosen.has(key)) chosen.set(key, `${key[0]},${some(numbers)}`);
        const table = chosen.get(key);
        if (!used.has(table)) used.set(table, new Set());
        used.get(table).add(value);
    }
    const out = [], known = new Map();
    for (const [table, values] of used) {
        const code = randomCode(values);
        out.push(codesSegment(...table.split(",").map(Number), code));
        known.set(table, codesOf(code));
    }
    const number = key => Number(chosen.get(key)?.[2] ?? 0);
    out.push(segment(0xda, scan.parts.length, scan.parts.flatMap((n, i) => [picture.parts[n].name, number(`0,${i}`) << 4 | number(`1,${i}`)]),
        scan.first, scan.last, scan.high << 4 | scan.low));
    pieces.forEach((piece, i) => {
        if (i) out.push(bytes(0xff, 0xd0 + (i - 1) % 8));
        out.push(codedBytes(piece.map(([key, value, bits]) => (key ? known.get(chosen.get(key)).get(value) : "") + bits).join(""), fill));
    });
    return Buffer.concat(out);
}

/* ---- Random files ---- */

const squaresOf = (picture, numbers) => numbers.reduce((sum, n) => sum + picture.parts[n].across * picture.parts[n].down, 0);

// All components, in one or more scans
export function sequentialScans(picture) {
    let numbers = [...picture.parts.keys()];
    const scans = [];
    while (numbers.length) {
        const chosen = numbers.filter(() => some(2));
        if (!chosen.length || chosen.length > 1 && squaresOf(picture, chosen) > 10) continue;
        scans.push({ parts: chosen, first: 0, last: 63, high: 0, low: 0 });
        numbers = numbers.filter(n => !chosen.includes(n));
    }
    return scans;
}

// A random progression (G.1.1.1), and how many bits are missing at its end for each component and level. Without `complete`,
// it may end early. The first scans leave out at most `most` bits.
export function progressiveScans(picture, { complete = true, most = 13 } = {}) {
    const state = picture.parts.map(() => Array(64).fill(null)), scans = [];
    while (state.flat().some(low => low !== 0)) {
        // The definition wants more of the first levels than their signs.
        if (!complete && often(15) && state.every(([low]) => low !== null && low <= picture.bits + 2)) break;
        const n = some(state.length), levels = state[n];
        let first = levels[0] !== null && often(70) ? some(64) : 0, last = first, chosen = [n];
        const high = levels[first];
        if (high === 0) continue;
        const low = high ? high - 1 : Math.min(most, often(97) ? one([0, 0, 1, 2, 3]) : between(4, 13));
        if (first === 0) {
            const both = [...state.keys()].filter(i => i === n || state[i][0] === high && often(70));
            if (squaresOf(picture, both) <= 10) chosen = both;
        } else {
            while (first > 1 && levels[first - 1] === high) first--;
            while (last < 63 && levels[last + 1] === high) last++;
            if (often(30)) [first, last] = [between(first, last), between(first, last)].sort((a, b) => a - b);
        }
        scans.push({ parts: chosen, first, last, high: high ?? 0, low });
        for (const i of chosen) state[i].fill(low, first, last + 1);
    }
    return { scans, state };
}

// What a decoder has to read for each component: the squares with something of the picture, and their levels in rows
function wanted(picture, state) {
    return picture.parts.map((p, i) => {
        const [columns, rows] = sizeOf(picture, p), all = fullSize(picture, p)[0];
        return many(columns * rows, n => {
            const square = p.levels[all * Math.floor(n / columns) + n % columns], found = Array(64);
            zigzag.forEach((at, k) => {
                const low = state ? state[i][k] : 0, size = Math.abs(square[k]);
                found[at] = low === null ? 0 : k === 0 ? square[k] >> low << low : Math.sign(square[k]) * (size >> low << low) + 0;
            });
            return found;
        });
    });
}

// For each component and level (in rows), does it get its last bit from a scan of its own?
function refined(picture, scans) {
    const found = picture.parts.map(() => Array(64).fill(false));
    for (const { parts, first, last, high } of scans)
        if (first && high === 1) for (let k = first; k <= last; k++) found[parts[0]][zigzag[k]] = true;
    return found;
}

// 64 steps in rows, and whether each of them has two bytes
function randomSteps(bits, baseline, drawn) {
    const most = one([3, 30, drawn || baseline ? 2 ** bits - 1 : 65535]), steps = many(64, () => between(1, most));
    return { steps, wide: Math.max(...steps) > 255 || !baseline && often(20) };
}

// Levels of any size, mostly zeros. No picture has most of them.
function randomLevels(count, bits) {
    const most = 2 ** (bits + 2) - 1, zeros = one([30, 80, 95, 99]), small = some(bits + 3);
    return many(count, () => {
        const plain = often(30);
        return many(64, k => k === 0 ? between(-most - 1, most) >> small : plain || often(zeros) ? 0 : between(-most, most) >> some(bits + 3));
    });
}

// The nearest levels for a plane with waves and an edge
function drawnLevels(columns, rows, bits, steps) {
    const [a, b, c, d] = many(4, () => some(1000) / 1000);
    return many(columns * rows, n => {
        const samples = many(64, i => {
            const x = n % columns * 8 + i % 8, y = Math.floor(n / columns) * 8 + (i >> 3);
            const light = 0.3 * Math.sin(a * x + b * y) + (c * x > d * y ? 0.2 : -0.2) + between(-40, 40) / 1000;
            return 2 ** bits * Math.min(0.499, Math.max(-0.5, light));
        });
        const strengths = strengthsOf(samples);
        return zigzag.map(i => Math.round(strengths[i] / steps[i]));
    });
}

const usual = [[[1, 1], [1, 1], [1, 1], [1, 1]], [[2, 1], [1, 1], [1, 1], [2, 1]], [[2, 2], [1, 1], [1, 1], [2, 2]], [[1, 2], [1, 1], [1, 1], [1, 2]],
    [[4, 1], [1, 1], [1, 1], [4, 1]]];

// Any sampling factors that are divisors of the largest ones
function randomFactors(count) {
    const side = () => {
        for (;;) {
            const factors = many(count, () => between(1, 4));
            if (factors.every(f => Math.max(...factors) % f === 0)) return factors;
        }
    };
    const across = side(), down = side();
    return many(count, i => [across[i], down[i]]);
}

// A picture with one, three or four components. It has no levels yet.
function randomPicture(w, h, bits) {
    const count = one([1, 3, 3, 3, 4]), factors = often(60) ? one(usual) : randomFactors(count), names = new Set();
    while (names.size < count) names.add(some(256));
    return { w, h, bits, parts: [...names].map((name, i) => ({ name, across: factors[i][0], down: factors[i][1], table: some(4) })) };
}

// Segments and bytes that mean nothing
function filler() {
    const data = noise(some(20));
    return one([[], [], Buffer.from([255, 255, 255]), segment(0xfe, data), segment(0xe5, data), segment(0xe0, "JFXX\0", data)]);
}

// A valid file with any features, and what is in it. If it's `drawn`, its levels come from a picture.
export function randomFile(w, h, drawn) {
    const process = some(3), baseline = process === 0, bits = !baseline && often(30) ? 12 : 8, picture = randomPicture(w, h, bits);
    const { scans, state } = process === 2 ? progressiveScans(picture, { complete: often(80) }) : { scans: sequentialScans(picture) };
    const tables = new Map(picture.parts.map(({ table }) => [table, randomSteps(bits, baseline, drawn)]));
    const segments = [...tables].map(([number, { steps, wide }]) => bytes(stepsSegment(number, steps, wide), filler()));
    // Tables can come before or behind the header.
    segments.splice(some(segments.length + 1), 0, frameHeader(picture, process));
    const out = [[255, 0xd8], filler(), ...segments], known = new Map();
    let interval = 0;
    for (const scan of scans) {
        if (often(30)) {
            interval = one([0, 1, 2, 3, 7, 20]);
            out.push(intervalSegment(interval));
        }
        if (process < 2 && often(30)) {
            // Another table for the components that come now or later
            const { table } = picture.parts[scan.parts[0]], other = randomSteps(bits, baseline, drawn);
            tables.set(table, other);
            out.push(stepsSegment(table, other.steps, other.wide));
        }
        for (const p of scan.parts.map(n => picture.parts[n])) {
            if (known.has(p)) continue;
            const { steps } = tables.get(p.table), [columns, rows] = fullSize(picture, p);
            known.set(p, steps);
            p.levels = drawn ? drawnLevels(columns, rows, bits, steps) : randomLevels(columns * rows, bits);
        }
        out.push(filler(), writeScan(picture, scan, { interval, numbers: baseline ? 2 : 4, fill: String(some(2)) }));
    }
    out.push(Array(some(3)).fill(255), [255, 0xd9], noise(one([0, 9])));
    const levels = wanted(picture, state), last = refined(picture, scans);
    return { file: bytes(...out.map(part => Buffer.from(part))), want: { w, h, bits, baseline, progressive: process === 2, scans: scans.length,
        components: picture.parts.map((p, i) => ({ across: p.across, down: p.down, steps: known.get(p), squares: sizeOf(picture, p), levels: levels[i], refined: last[i] })) } };
}

/* ---- Files with certain features ---- */

// A picture that is always the same, and its tables of steps
export function fixedPicture(factors, { bits = 8, names = [1, 2, 3, 4, 5], w = 40, h = 24 } = {}) {
    const steps = [many(64, k => 2 + (k >> 2) + k % 3), many(64, k => 3 + Math.floor(k / 3))].slice(0, factors.length);
    const picture = { w, h, bits, parts: factors.map(([across, down], i) => ({ name: names[i], across, down, table: Math.min(i, 1) })) };
    for (const p of picture.parts) p.levels = drawnLevels(...fullSize(picture, p), bits, steps[p.table]);
    return { picture, steps };
}

// This picture with these scans: [components, first, last, high, low]
export function fixedFile({ picture, steps }, process, scans, interval = 0) {
    return bytes([255, 0xd8], interval ? intervalSegment(interval) : [], ...steps.map((list, i) => stepsSegment(i, list, list.some(step => step > 255))), frameHeader(picture, process),
        ...scans.map(([parts, first, last, high, low]) => writeScan(picture, { parts, first, last, high, low }, { interval, numbers: 2 })), [255, 0xd9]);
}

export const together = [[[0, 1, 2], 0, 63, 0, 0]], apart = count => many(count, i => [[i], 0, 63, 0, 0]);
export const progression = [[[0, 1, 2], 0, 0, 0, 1], [[0], 1, 5, 0, 2], [[2], 1, 63, 0, 1], [[1], 1, 63, 0, 1], [[0], 6, 63, 0, 2],
    [[0], 1, 63, 2, 1], [[0, 1, 2], 0, 0, 1, 0], [[2], 1, 63, 1, 0], [[1], 1, 63, 1, 0], [[0], 1, 63, 1, 0]];

// A gray file with 8 rows. Each scan has its band (Ss, Se, Ah, Al) and its codes: [0 for first levels or 1 for others, value,
// bits behind it], or [null, 0, bits]. All codes have 8 bits.
export function byHand(process, scans, { w = 8, bits = 8 } = {}) {
    const out = [[255, 0xd8], stepsSegment(0, Array(64).fill(1)), frameHeader({ w, h: 8, bits, parts: [{ name: 1, across: 1, down: 1, table: 0 }] }, process)];
    for (const [[first, last, high, low], codes] of scans) {
        const values = [0, 1].map(kind => [...new Set(codes.filter(code => code[0] === kind).map(code => code[1]))].sort((a, b) => a - b));
        values.forEach((list, kind) => {
            if (list.length) out.push(codesSegment(kind, 0, { counts: [0, 0, 0, 0, 0, 0, 0, list.length, 0, 0, 0, 0, 0, 0, 0, 0], values: list }));
        });
        out.push(segment(0xda, 1, 1, 0, first, last, high << 4 | low));
        out.push(codedBytes(codes.map(([kind, value, more]) => (kind === null ? "" : binary(values[kind].indexOf(value), 8)) + more).join("")));
    }
    return bytes(...out, [255, 0xd9]);
}

/* ---- Changes ---- */

// The segments of a file, with their markers. Those of scans end with their coded data. The file has no fill bytes.
export function split(file) {
    const found = [file.subarray(0, 2)];
    let at = 2;
    while (file[at + 1] !== 0xd9) {
        let end = at + 2 + file.readUInt16BE(at + 2);
        if (file[at + 1] === 0xda) while (file[end] !== 255 || file[end + 1] === 0 || (file[end + 1] & 0xf8) === 0xd0) end++;
        found.push(file.subarray(at, end));
        at = end;
    }
    return [...found, file.subarray(at)];
}

// A file where change(segment) replaces the segment number n with this marker
export function replaced(file, marker, change, n = 0) {
    const parts = split(file), i = [...parts.keys()].filter(i => parts[i][1] === marker)[n];
    return bytes(...parts.slice(0, i), change(parts[i]), ...parts.slice(i + 1));
}

// A file with more bytes behind this segment
export const behind = (file, marker, more, n = 0) => replaced(file, marker, segment => bytes(segment, more), n);

// A change of the bytes from this place on, for `replaced`
export const put = (at, ...values) => segment => bytes(segment.subarray(0, at), values, segment.subarray(at + values.length));

// Change, remove or add some bytes.
export function changed(file) {
    let data = [...file];
    for (let n = one([1, 1, 2, 3]); n; n--) {
        const i = between(2, data.length - 1);
        one([() => { data[i] ^= 1 << some(8); }, () => { data[i] = one([0, 0xff, 0xd9, 0xda]); }, () => { data.splice(i, 1); },
            () => { data.splice(i, 0, some(256)); }, () => { data[i] = some(256); }, () => { data[i] = some(256); }])();
    }
    return Buffer.from(data);
}
