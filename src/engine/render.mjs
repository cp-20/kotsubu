// Cold paths use independent Wasm memories. All views obtained from a
// decoder are consumed before advancing it, closing it or awaiting I/O.
import { animation, convert } from "./core.mjs";
import { encodeMovie } from "./sequence.mjs";
export { writeAvif } from "./sequence.mjs";

function readFrames(v, reader, p, av) {
    if (reader.frames > 1) return p.format === "avif"
        ? encodeMovie(v, reader, p, av) : animation(v, reader, p);
    const frame = reader.next();
    return frame.status ? frame : convert(v, frame.data, "rgba", p, reader);
}

// A still picture with our own decoder, which also makes it smaller. The status is 415 for what needs the libraries.
export function readAvif(v, av, bytes, p) {
    const ptr = av._malloc(bytes.length);
    if (!ptr) return { status: 413 };
    try {
        av.HEAPU8.set(bytes, ptr);
        const at = av._read_still(ptr, bytes.length, p.width, p.height, p.ways ?? 0) >>> 2;
        const [status, , , , originalWidth, originalHeight, width, height, pixels] = av.HEAPU32.subarray(at, at + 9);
        return status ? { status } : { ...convert(v, av.HEAPU8.subarray(pixels, pixels + width * height * 4), "rgba", p, { width, height }), originalWidth, originalHeight };
    } finally {
        av._read_free();
        av._free(ptr);
    }
}

// An animation, layers, or whatever else our own decoder leaves to the libraries. They also write animations.
export function readRareAvif(v, av, bytes, p) {
    const ptr = av._malloc(24 + bytes.length);
    if (!ptr) return { status: 413 };
    let handle;
    try {
        av.HEAPU8.set(bytes, ptr + 24);
        handle = av._av_open(ptr + 24, bytes.length, ptr);
        const i = ptr >>> 2;
        const [width, height, frames, loops, pixels] = av.HEAPU32.subarray(i, i + 5);
        if (!handle) return { status: width };
        return readFrames(v, {
            width, height, frames, loops,
            next() {
                const status = av._av_next(handle, ptr);
                return status ? { status } : {
                    data: av.HEAPU8.subarray(pixels, pixels + width * height * 4),
                    ms: av.HEAPU32[i + 5],
                };
            },
        }, p, av);
    } finally {
        if (handle) av._av_close(handle);
        av._free(ptr);
    }
}

export function readHeic(v, lib, bytes, p) {
    const ptr = lib._malloc(16 + bytes.length);
    if (!ptr) return { status: 413 };
    try {
        lib.HEAPU8.fill(0, ptr, ptr + 16);
        lib.HEAPU8.set(bytes, ptr + 16);
        const status = lib._heic_read(ptr + 16, bytes.length, ptr);
        if (status) return { status };
        const pos = ptr >>> 2;
        const [, pixels, width, height] = lib.HEAPU32.subarray(pos, pos + 4);
        return convert(v, lib.HEAPU8.subarray(pixels, pixels + width * height * 4), "rgba", p, { width, height });
    } finally {
        lib._heic_release(ptr);
        lib._free(ptr);
    }
}
