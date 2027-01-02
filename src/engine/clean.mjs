// Pictures as they are, but without what the camera has written: the place, the time, the device, and a film or a second photo behind the first one. The order of
// the colors (ICC) and how to turn the picture stay. Nothing is decoded, and nothing waits for the end of the file. Only known parts stay, so whatever else
// somebody hides in such a file is gone, too.
import { open } from "./input.mjs";

const KEEP = 0, DROP = 1, WIPE = 2, PIECE = 128 << 10, AT_ONCE = 64 << 10, MOST = 4 << 20;
const u16 = (b, i) => b[i] << 8 | b[i + 1], u32 = (b, i) => b[i] * 0x1000000 + (b[i + 1] << 16 | b[i + 2] << 8 | b[i + 3]);
const name = (b, i, n = 4) => String.fromCharCode(...b.subarray(i, i + n)), end = [[DROP, Infinity]];

/** How to turn the picture, from the TIFF data at `i`: 1 to 8, or 0 */
function turn(b, i, stop) {
    const little = b[i] === 0x49, at = i + 4;
    if (stop - i < 14 || name(b, i, 2) !== (little ? "II" : "MM")) return 0;
    const two = k => little ? b[k] | b[k + 1] << 8 : u16(b, k), list = i + (little ? two(at) + two(at + 2) * 65536 : u32(b, at));
    for (let k = list + 2, n = list + 2 <= stop ? two(list) : 0; n-- && k + 12 <= stop; k += 12) if (two(k) === 0x112) { const how = two(k + 8); return how >= 1 && how <= 8 ? how : 0; }
    return 0;
}
/** TIFF data that only has this: 26 bytes */
const turned = how => [0x4d, 0x4d, 0, 42, 0, 0, 0, 8, 0, 1, 1, 0x12, 0, 3, 0, 0, 0, 1, 0, how, 0, 0, 0, 0, 0, 0];

// Each of these looks at the part that begins at `r`, and says what to do with the next bytes. Without an answer, it needs more of them.
// With `false`, nobody can know where the camera's data is.

function jpeg() {
    let codes = false, over = false;
    return (b, r) => {
        if (over) return end;
        if (codes) {
            let i = r;
            // Inside of the codes, 255 is always followed by 0, or by a marker where a reader can start again.
            for (;;) {
                i = b.indexOf(255, i);
                if (i < 0) { i = b.length; break; }
                const next = b[i + 1];
                if (next === 0 || next >= 0xd0 && next <= 0xd7) i += 2; else if (next === 255) i++; else break;
            }
            if (i > r) return [[KEEP, Math.min(i, b.length) - r]];
            if (i + 1 >= b.length) return;
            codes = false;
        }
        if (b.length - r < 2) return;
        const marker = b[r + 1];
        if (b[r] !== 255) return end;
        if (marker === 255) return [[DROP, 1]];
        if (marker === 0xd8) return [[KEEP, 2]];
        if (marker === 0xd9) { over = true; return [[KEEP, 2]]; }
        if (b.length - r < 4) return;
        const n = 2 + u16(b, r + 2);
        if (n < 4) return end;
        if (b.length - r < n) return;
        codes = marker === 0xda;
        const is = text => name(b, r + 4, text.length) === text;
        if (marker === 0xe1 && is("Exif\0")) {
            const how = turn(b, r + 10, r + n);
            if (how < 2 || n < 36) return [[DROP, n]];
            b.set([0, 34], r + 2);
            b.set(turned(how), r + 10);
            return [[KEEP, 36], [DROP, n - 36]];
        }
        const other = marker >= 0xe0 && marker <= 0xef ? !(marker === 0xe0 && is("JFIF\0") || marker === 0xe2 && is("ICC_PROFILE\0") || marker === 0xee && is("Adobe")) : marker === 0xfe;
        return [[other ? DROP : KEEP, n]];
    };
}

const PNG = new Set("IHDR PLTE IDAT IEND tRNS gAMA cHRM sRGB iCCP cICP mDCV cLLI mDCv cLLi sBIT bKGD pHYs hIST sPLT acTL fcTL fdAT".split(" "));
function crc(b, i, stop) { let c = -1; for (; i < stop; i++) { c ^= b[i]; for (let k = 8; k--;) c = c >>> 1 ^ (c & 1 ? 0xedb88320 : 0); } return ~c; }
function png() {
    let begun = false, over = false;
    return (b, r) => {
        if (over) return end;
        if (!begun) { begun = true; return [[KEEP, 8]]; }
        if (b.length - r < 8) return;
        const n = 12 + u32(b, r), kind = name(b, r + 4);
        if (n > 2 ** 31) return end;
        over = kind === "IEND";
        if (kind !== "eXIf" || n < 38 || n > AT_ONCE) return [[PNG.has(kind) ? KEEP : DROP, n]];
        if (b.length - r < n) return;
        const how = turn(b, r + 8, r + n - 4);
        if (how < 2) return [[DROP, n]];
        b.set([0, 0, 0, 26], r);
        b.set(turned(how), r + 8);
        const sum = crc(b, r + 4, r + 34);
        b.set([sum >>> 24, sum >>> 16, sum >>> 8, sum], r + 34);
        return [[KEEP, 38], [DROP, n - 38]];
    };
}

// The first bytes say how long a WebP file is, and the camera's data comes at the end. So its place stays, but without anything in it.
const WEBP = new Set(["VP8 ", "VP8L", "VP8X", "ALPH", "ANIM", "ANMF", "ICCP"]);
function webp() {
    let left = 0, begun = false;
    return (b, r) => {
        if (!begun) { begun = true; left = (b[r + 4] | b[r + 5] << 8 | b[r + 6] << 16) + b[r + 7] * 0x1000000 - 4; return [[KEEP, 12]]; }
        if (left < 8) return end;
        if (b.length - r < 9) return;
        const size = (b[r + 4] | b[r + 5] << 8 | b[r + 6] << 16) + b[r + 7] * 0x1000000, n = Math.min(left, 8 + size + size % 2), kind = name(b, r);
        if (kind === "EXIF" && n >= 34 && n <= AT_ONCE) {
            if (b.length - r < n) return;
            const how = turn(b, r + (name(b, r + 8, 4) === "Exif" ? 14 : 8), r + n);
            left -= n;
            if (how < 2) return [[KEEP, 8], [WIPE, n - 8]];
            b.set(turned(how), r + 8);
            return [[KEEP, 34], [WIPE, n - 34]];
        }
        left -= n;
        // Without the sign for XMP
        if (kind === "VP8X") b[r + 8] &= ~4;
        return WEBP.has(kind) ? [[KEEP, n]] : [[KEEP, 8], [WIPE, n - 8]];
    };
}

/** Where AVIF and HEIC files have the camera's data, as [from, to] in the file. Nothing if somebody can't know that. */
function places(b, r, stop, at) {
    const inner = {}, hidden = new Set, found = [];
    for (let i = r; i + 8 <= stop;) { const n = u32(b, i); if (n < 8 || i + n > stop) return; inner[name(b, i + 4)] ??= [i + 8, i + n]; i += n; }
    const { iinf, iloc, idat } = inner;
    if (!iinf || !iloc) return found;
    for (let i = iinf[0] + (b[iinf[0]] ? 8 : 6); i + 16 <= iinf[1];) {
        const n = u32(b, i), long = b[i + 8] === 3 ? 2 : 0, kind = name(b, i + 16 + long);
        if (n < 20) return;
        if (kind === "Exif" || kind === "mime" || kind === "uri ") hidden.add(long ? u32(b, i + 12) : u16(b, i + 12));
        i += n;
    }
    let i = iloc[0];
    const version = b[i], sizes = u16(b, i + 4), number = bits => { const n = sizes >> bits & 15; let value = 0; for (let k = 0; k < n; k++) value = value * 256 + b[i++]; return value; }, id = () => { const value = version < 2 ? u16(b, i) : u32(b, i); i += version < 2 ? 2 : 4; return value; };
    i += 6;
    for (let n = id(); n--;) {
        if (i >= iloc[1]) return;
        const secret = hidden.has(id()), way = version ? b[i + 1] & 15 : 0;
        i += version ? 4 : 2;
        const base = number(4);
        i += 2;
        for (let parts = u16(b, i - 2); parts--;) {
            if (version) number(0);
            const from = base + number(12), size = number(8);
            if (!secret) continue;
            if (!size || way > 1 || way && !idat) return;
            found.push(way ? [at + idat[0] - r + from, at + idat[0] - r + from + size] : [from, from + size]);
        }
    }
    return found;
}
// The places of everything are numbers in these files, so nothing may move.
const BOXES = new Set(["ftyp", "meta", "mdat", "moov", "free", "skip"]);
function heif() {
    let secrets;
    return (b, r, at) => {
        if (b.length - r < 16) return;
        const kind = name(b, r + 4), short = u32(b, r), n = short === 1 ? u32(b, r + 8) * 2 ** 32 + u32(b, r + 12) : short || Infinity;
        if (n < 8) return end;
        if (!BOXES.has(kind)) { b.set([0x66, 0x72, 0x65, 0x65], r + 4); return [[KEEP, short === 1 ? 16 : 8], [WIPE, n - (short === 1 ? 16 : 8)]]; }
        if (kind === "meta" && !secrets) {
            if (n > MOST) return false;
            if (b.length - r < n) return;
            secrets = places(b, r + 12, r + n, at + 12)?.sort((a, b) => a[0] - b[0]);
        }
        // Something before the list of what is where
        if (!secrets && kind !== "ftyp" && kind !== "free") return false;
        const steps = [];
        let from = at;
        for (const [a, z] of secrets ?? []) if (z > from && a < at + n) { if (a > from) steps.push([KEEP, a - from]); const to = Math.min(z, at + n), start = Math.max(a, from); steps.push([WIPE, to - start]); from = to; }
        return [...steps, [KEEP, at + n - from]];
    };
}

/** What can take the camera's data out of this file. `false`: nothing can, and it may have some. Without an answer, it's a kind that has none. */
export function kindOf(b) {
    if (u16(b, 0) === 0xffd8) return jpeg();
    if (u32(b, 0) === 0x89504e47) return png();
    if (name(b, 0) === "RIFF" && name(b, 8) === "WEBP") return webp();
    if (name(b, 4) === "ftyp") return heif();
    if (/^(II[*+]\0|MM\0[*+])/.test(name(b, 0))) return false;
}

/** A function that gets the bytes of a file, one piece after another, and moves what stays to the front of each: [how many stay, how many it has used, if that's all, if it isn't possible] */
export function filter(look) {
    let steps = [], at = 0;
    return b => {
        let r = 0, w = 0;
        while (r < b.length) {
            if (!steps.length) { const next = look(b, r, at); if (next === false) return [w, b.length, true, true]; if (!next) break; steps = next.filter(([, n]) => n > 0); continue; }
            const step = steps[0], n = Math.min(step[1], b.length - r);
            if (step[1] === Infinity && step[0] === DROP) return [w, b.length, true];
            if (step[0] !== DROP) { if (w !== r) b.copyWithin(w, r, r + n); if (step[0] === WIPE) b.fill(0, w, w + n); w += n; }
            r += n; at += n;
            if (!(step[1] -= n)) steps.shift();
        }
        return [w, r, false];
    };
}

/** The same picture as a stream, without the camera's data. Nothing if that isn't possible. */
export async function clean(body) {
    const reader = open(body), direct = !!reader.readAtLeast;
    let rest = new Uint8Array(0), feed;
    /** What isn't used yet, and more behind it, in memory that belongs to nobody else */
    async function more() {
        const size = Math.max(PIECE, 2 * rest.length);
        if (direct) {
            const room = new Uint8Array(size);
            room.set(rest);
            const { value, done } = await reader.readAtLeast(Math.min(AT_ONCE, size - rest.length), new Uint8Array(room.buffer, rest.length));
            return [new Uint8Array(value.buffer, 0, rest.length + value.length), done];
        }
        const { value, done } = await reader.read();
        if (done) return [rest, true];
        const all = new Uint8Array(rest.length + value.length);
        all.set(rest);
        all.set(value, rest.length);
        return [all, false];
    }
    async function next() {
        for (;;) {
            const [b, done] = await more(), [kept, used, over] = feed ? feed(b) : [b.length, b.length];
            if (over && !done) reader.cancel().catch(() => {});
            // A copy, because the stream takes the whole buffer with it.
            rest = b.slice(used);
            if (kept || done || over) return [b.subarray(0, kept), done || over];
            if (rest.length > MOST) throw new Error("A part of this picture is too long.");
        }
    }
    let first, done = false;
    do [first, done] = await more(); while (!done && (rest = first).length < 16);
    rest = first;
    const look = first.length < 16 ? undefined : kindOf(first);
    if (look === false) { reader.cancel().catch(() => {}); return; }
    feed = look && filter(look);
    const [kept, used, over, lost] = feed ? feed(first) : [first.length, first.length];
    if (lost) { reader.cancel().catch(() => {}); return; }
    rest = first.slice(used);
    let ready = [first.subarray(0, kept), done || over];
    if (over && !done) reader.cancel().catch(() => {});
    return new ReadableStream({
        // Only such a stream can go to another thread or computer.
        type: "bytes",
        async pull(controller) {
            const [bytes, last] = ready ?? await next();
            ready = undefined;
            if (bytes.length) controller.enqueue(bytes);
            if (last) controller.close();
        },
        cancel: reason => reader.cancel(reason),
    }, { highWaterMark: 0 });
}
