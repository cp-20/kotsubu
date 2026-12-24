const ids = { webp: 0, png: 1, jpeg: 2, "baseline-jpeg": 3, avif: 4, rgba: 4 };
const names = ["webp", "png", "jpeg", "jpeg", "rgba"];

// Search effort does not change the VP8L pixels. Explicit quality below
// 100 keeps the VP8 quality setting independent from the effort.
export function effort(bytes, kind, p) {
    if (p.quality !== 100) return 2;
    if (kind === "jpeg" && p.width >= 128) return 0;
    if (kind === "png" && bytes.length >= 26 && bytes[25] === 2) {
        const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
        const w = view.getUint32(16), h = view.getUint32(20);
        if (Math.min(p.width || w, Math.max(w, h)) >= 128 && bytes.length * 4 >= w * h * 3)
            return 0;
    }
    return 1;
}

// Read a Result of codec.c: words, then a list of the pieces of the file.
export function result(v, at, target) {
    const h = v.HEAPU32, i = at >>> 2;
    const [status, width, height, originalWidth, originalHeight, frames, general, first, , size] =
        h.subarray(i, i + 10);
    if (status) {
        v._free_output();
        return { status };
    }
    const data = new Uint8Array(size);
    let offset = 0;
    for (let piece = first >>> 2; piece; piece = h[piece] >>> 2) {
        const start = h[piece + 1], length = h[piece + 2];
        data.set(v.HEAPU8.subarray(start, start + length), offset);
        offset += length;
    }
    v._free_output();
    return {
        data, kind: names[target], width, height, originalWidth, originalHeight, frames,
        path: general ? "general" : "fast",
    };
}

export function convert(v, bytes, kind, p, budget = 0, raw) {
    const target = ids[p.format];
    if (target === undefined) return { status: 400 };
    const ptr = v._malloc(bytes.length);
    if (!ptr) return { status: 413 };
    v.HEAPU8.set(bytes, ptr);
    // This frees the input.
    return result(v, v._proxy_convert(ptr, bytes.length, p.width, p.height, p.quality, effort(bytes, kind, p),
        target, raw?.width ?? 0, raw?.height ?? 0, budget, raw?.orientation ?? 1,
        raw?.kernel ?? (raw?.frames > 1 ? 1 : 0), p.careful), target);
}

// What to do with an SVG file. Its size is always known afterwards.
export const DRAW = 1, CLEAN = 2;

// The result has a `vector` too for CLEAN, even if drawing fails. It is `safe`
// to use the source instead if both are the same.
export function convertSvg(v, bytes, p, needed) {
    const target = ids[p.format] ?? 0;
    const ptr = v._malloc(bytes.length);
    if (!ptr) return { status: 413 };
    v.HEAPU8.set(bytes, ptr);
    const at = v._svg_convert(ptr, bytes.length, p.width, p.height, p.quality, effort(bytes, "svg", p), target, needed);
    const [vector, length, safe] = v.HEAPU32.subarray(at / 4 + 10, at / 4 + 13);
    const clean = vector ? v.HEAPU8.slice(vector, vector + length) : undefined;
    const output = result(v, at, target);
    if (clean) {
        output.vector = clean;
        output.safe = !!safe;
    }
    return output;
}

export function animation(v, reader, p) {
    const target = ids[p.format];
    if (target !== ids.webp && target !== ids.png) return { status: 409 };
    const { width, height, frames, loops } = reader;
    const s = v._sequence_new(width, height, frames, loops, p.width, p.height, p.quality,
        p.quality === 100 ? 1 : 2, target, reader.orientation ?? 1, p.careful);
    if (!s) return { status: 413 };
    const size = width * height * 4;
    const ptr = v._malloc(size);
    try {
        if (!ptr) return { status: 413 };
        for (let i = 0; i < frames; i++) {
            const frame = reader.next();
            if (frame.data?.length !== size) return { status: frame.status || 422 };
            v.HEAPU8.set(frame.data, ptr);
            const status = v._sequence_push(s, ptr, size, frame.ms);
            if (status) return { status };
        }
        return result(v, v._sequence_output(s), target);
    } finally {
        if (ptr) v._free(ptr);
        v._sequence_free(s);
    }
}
