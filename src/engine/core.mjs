// The proofs of codec.c, gif.c and memory.c rely on four rules for JavaScript:
// - A block from _malloc() has the size that is passed along with it, and is freed once.
// - Nobody uses a handle after the function that frees it.
// - Every result is free again before the next one.
// - Nobody uses an instance after an exception (modules.mjs lets go of it).
// Everything else is checked there: numbers, files, and calls in another order.
import { PIECE } from "./arriving.mjs";
import { boundsOf, qualityOf } from "./options.mjs";

// The last two leave it open, see pick.mjs.
const ids = { webp: 0, png: 1, jpeg: 2, "baseline-jpeg": 3, rgba: 4, avif: 5, auto: 6, simple: 7 };
// The module for AVIF files gets pixels or planes, and writes the file.
const names = ["webp", "png", "jpeg", "jpeg", "rgba", "rgba"];
// Exact pixels can't come from planes.
const targetOf = p => ids[p.format === "avif" && p.quality === 100 ? "rgba" : p.format];

// Join the pieces of an Output, whose words start at i. See output.h.
export function join(v, i) {
    const h = v.HEAPU32, data = new Uint8Array(h[i + 2]);
    let offset = 0;
    for (let piece = h[i] >>> 2; piece; piece = h[piece] >>> 2) {
        const start = h[piece + 1], length = h[piece + 2];
        data.set(v.HEAPU8.subarray(start, start + length), offset);
        offset += length;
    }
    return data;
}

// Read a Result of codec.c: words, then the file. With an AVIF file of more than `most` bytes, belowAvif() may find a better WebP file, if this isn't 0.
// `p` is what somebody asked for, and only large JPEG files have a limit for that.
export function result(v, at, p, jpeg) {
    const h = v.HEAPU32, i = at >>> 2;
    const [status, width, height, originalWidth, originalHeight, frames, general] = h.subarray(i, i + 7);
    if (status) {
        v._free_output();
        // The reader of JPEG files has taken the size of the source, but it's one of those that only become much smaller pictures.
        const source = Math.max(originalWidth, originalHeight), part = p?.place ? Math.max(Math.min(originalWidth, originalHeight * p.width / p.height), Math.min(originalHeight, originalWidth * p.height / p.width)) : source;
        return { status, half: jpeg && status === 413 && (source > 8192 || originalWidth * originalHeight > 52428800) && 2 * Math.max(width, height) > part };
    }
    const data = join(v, i + 7), [colors, length, most, target] = h.subarray(i + 13, i + 17);
    // What the colors of samples mean, for the module that writes AVIF files
    const meaning = length ? { colors: v.HEAPU8.slice(colors, colors + length) } : {};
    v._free_output();
    return {
        data, most, ...meaning, kind: names[target], width, height, originalWidth, originalHeight, frames,
        path: general & 1 ? "general" : "fast", planes: general >> 1,
    };
}

export function convert(v, bytes, kind, p, raw) {
    const target = targetOf(p);
    if (target === undefined) return { status: 400 };
    // Pixels can have a color profile, or two numbers in its place. See take_colors() in codec.c.
    const colors = raw?.colors ?? [], size = bytes.length + colors.length;
    const ptr = v._malloc(size);
    if (!ptr) return { status: 413 };
    v.HEAPU8.set(bytes, ptr);
    v.HEAPU8.set(colors, ptr + bytes.length);
    // This frees the block, whose size is the second argument.
    return result(v, v._proxy_convert(ptr, size, ...boundsOf(p), qualityOf(p), target | p.ways,
         raw?.width ?? 0, raw?.height ?? 0, raw?.orientation ?? 1,
        raw?.frames > 1 ? 1 : 0, p.careful), p, bytes[0] === 0xff && bytes[1] === 0xd8);
}

/** The same for a JPEG file that is still coming, as a machine for follow() in arriving.mjs */
export function convertComing(v, source, p) {
    const target = targetOf(p);
    if (target === undefined || !v._coming_start(source.size, source.head.length, ...boundsOf(p), qualityOf(p), target | p.ways)) return;
    // Each piece costs a bit. So there are fewer if nobody waits for them.
    const size = source.whole ? 4 * PIECE : PIECE;
    return {
        take(bytes, ended) {
            for (let i = 0; i < bytes.length || ended; i += size) {
                const part = bytes.subarray(i, i + size), last = ended && i + size >= bytes.length, at = v._coming_room(part.length);
                if (at) v.HEAPU8.set(part, at);
                const state = at ? v._coming_step(part.length, last) : 2;
                if (state === 1) return result(v, v._coming_result(), p, true);
                if (state === 2 && source.whole) return { again: source.whole };
                if (state === 2) {
                    const start = v._coming_bytes(), length = v._coming_length(), rest = at ? bytes.subarray(i + size) : bytes.subarray(i), all = new Uint8Array(length + rest.length);
                    all.set(v.HEAPU8.subarray(start, start + length));
                    all.set(rest, length);
                    return { again: all };
                }
            }
        },
        end: () => v._coming_end(),
    };
}

/** A large JPEG file that is all there. So the module only needs memory for a part of it at a time. Returns nothing if this file needs the usual way. */
export function convertLarge(v, bytes, p) {
    const machine = convertComing(v, { size: bytes.length, head: bytes, whole: bytes }, p);
    if (!machine) return;
    try {
        const result = machine.take(bytes, false) ?? machine.take(new Uint8Array(0), true);
        // The usual way says what is wrong.
        return result.again || result.status ? undefined : result;
    } finally {
        machine.end();
    }
}

// The size of an AVIF file is known now. A WebP file without losses is the result if it's shorter, or only a
// little longer. See webp-choice.h.
export function belowAvif(v, raw, p, avif) {
    const { data, colors = [] } = raw, size = data.length + colors.length, ptr = v._malloc(size);
    if (!ptr) return { status: 413 };
    v.HEAPU8.set(data, ptr);
    v.HEAPU8.set(colors, ptr + data.length);
    // This frees the block, too.
    return result(v, v._webp_below(ptr, size, raw.width, raw.height, qualityOf(p, raw), p.ways, avif));
}

// The same JPEG picture with fewer bytes, and exactly the same pixels. See jpeg-repack.h.
export function repack(v, bytes, ways) {
    const ptr = v._malloc(bytes.length);
    if (!ptr) return { status: 413 };
    v.HEAPU8.set(bytes, ptr);
    return { ...result(v, v._proxy_repack(ptr, bytes.length, ways)), path: "repacked" };
}

// What to do with an SVG file. Its size is always known afterwards.
export const DRAW = 1, CLEAN = 2;

// The result has a `vector` too for CLEAN, even if drawing fails. It is `safe`
// to use the source instead if both are the same.
export function convertSvg(v, bytes, p, needed) {
    const target = targetOf(p) ?? 0;
    const ptr = v._malloc(bytes.length);
    if (!ptr) return { status: 413 };
    v.HEAPU8.set(bytes, ptr);
    // The same is true for this. The cleaned file belongs to the result.
    const at = v._svg_convert(ptr, bytes.length, ...boundsOf(p), qualityOf(p), target | p.ways, needed);
    const [vector, length, safe] = v.HEAPU32.subarray(at / 4 + 10, at / 4 + 13);
    const clean = vector ? v.HEAPU8.slice(vector, vector + length) : undefined;
    const output = result(v, at);
    if (clean) {
        output.vector = clean;
        output.safe = !!safe;
    }
    return output;
}

export function animation(v, reader, p) {
    const target = ids[p.format];
    if (target !== ids.webp && target !== ids.png) return { status: 409 };
    const { width, height, frames, loops, colors = [] } = reader, size = width * height * 4;
    // First for the colors, and then for each frame
    const ptr = v._malloc(Math.max(size, colors.length));
    if (!ptr) return { status: 413 };
    let s;
    try {
        v.HEAPU8.set(colors, ptr);
        s = v._sequence_new(width, height, frames, loops, ...boundsOf(p), p.quality,
            target | p.ways, reader.orientation ?? 1, p.careful, ptr, colors.length);
        if (!s) return { status: 413 };
        for (let i = 0; i < frames; i++) {
            const frame = reader.next();
            if (frame.data?.length !== size) return { status: frame.status || 422 };
            v.HEAPU8.set(frame.data, ptr);
            // This changes the pixels, but the block stays.
            const status = v._sequence_push(s, ptr, size, frame.ms);
            if (status) return { status };
        }
        return result(v, v._sequence_output(s));
    } finally {
        v._free(ptr);
        // The end of the handle, whatever happened
        if (s) v._sequence_free(s);
    }
}
