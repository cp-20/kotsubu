const ids = { webp: 0, png: 1, jpeg: 2, "baseline-jpeg": 3, avif: 4, rgba: 4, "png-frame": 5 };
const names = ["webp", "png", "jpeg", "jpeg", "rgba", "png"];
// Result in codec.c is nine 32-bit words. Align the following input.
const slots = 40;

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

export function result(v, ptr, target, status) {
    if (status === 416) return { status, orientation: v.HEAPU32[(ptr >>> 2) + 8] };
    if (status) return { status };
    const i = ptr >>> 2;
    const h = v.HEAPU32, out = h[i], size = h[i + 1];
    try {
        if (!out || !size || out + size > v.HEAPU8.byteLength) return { status: 500 };
        return {
            data: v.HEAPU8.slice(out, out + size), kind: names[target],
            width: h[i + 2], height: h[i + 3], originalWidth: h[i + 4], originalHeight: h[i + 5],
            frames: h[i + 6], path: h[i + 7] ? "general" : "fast",
        };
    } finally {
        if (out) v._free_output(out);
    }
}


export function convert(v, bytes, kind, p, budget = 0, raw) {
    const target = ids[p.format];
    if (target === undefined) return { status: 400 };
    const ptr = v._malloc(slots + bytes.length);
    if (!ptr) return { status: 413 };
    try {
        v.HEAPU8.set(bytes, ptr + slots);
        const status = v._proxy_convert(ptr + slots, bytes.length, p.width, p.height,
            p.quality, effort(bytes, kind, p), target, raw?.width ?? 0, raw?.height ?? 0, budget, ptr,
            raw?.orientation ?? 1, raw?.kernel ?? (raw?.frames > 1 ? 1 : 0));
        return result(v, ptr, target, status);
    } finally {
        v._free(ptr);
    }
}

export function animation(v, reader, p) {
    if (p.format !== "webp") return { status: 409 };
    const { width, height, frames, loops } = reader;
    const s = v._sequence_new(width, height, frames, loops, p.width, p.height, p.quality,
        p.quality === 100 ? 1 : 2, reader.orientation ?? 1);
    if (!s) return { status: 413 };
    const size = width * height * 4;
    const ptr = v._malloc(slots + size);
    try {
        if (!ptr) return { status: 413 };
        for (let i = 0; i < frames; i++) {
            const frame = reader.next();
            if (!frame || frame.data.length !== size) return { status: 422 };
            v.HEAPU8.set(frame.data, ptr + slots);
            const status = v._sequence_push(s, ptr + slots, size, frame.ms);
            if (status) return { status };
        }
        return result(v, ptr, 0, v._sequence_output(s, ptr));
    } finally {
        if (ptr) v._free(ptr);
        v._sequence_free(s);
    }
}
