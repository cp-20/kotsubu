// Cold paths use independent Wasm memories. All views obtained from a
// decoder are consumed before advancing it, closing it or awaiting I/O.
import { animation, convert } from "./core.mjs";
import { resizeMovie } from "./sequence.mjs";
export { writeAvif } from "./sequence.mjs";

// With three modules, this many pixels of a frame are the most. Up to here, the one that writes needs at most 16 MiB.
const mostNextToWriter = 500000;

// An animation. Without `writer`, the module that writes AVIF files, the status is 409 if it's needed. With `p.measures`, no frame is read.
function readMovie(v, av, file, size, p, writer) {
    if (p.format === "avif" && !writer) return { status: 409 };
    const at = av._read_movie(file, size) >>> 2;
    const [status, width, height, frames, loops, pixels, , , colors, length] = av.HEAPU32.subarray(at, at + 10);
    if (status) return { status };
    if (p.measures) return { originalWidth: width, originalHeight: height, frames };
    const reader = {
        width, height, frames, loops, most: mostNextToWriter, colors: av.HEAPU8.slice(colors, colors + length),
        next() {
            const status = av._read_frame();
            return status ? { status } : { data: av.HEAPU8.subarray(pixels, pixels + width * height * 4), ms: av.HEAPU32[at + 6] };
        },
    };
    return writer ? resizeMovie(v, reader, p, writer) : animation(v, reader, p);
}

// A still picture becomes smaller at the same time.
export function readAvif(v, av, bytes, p, writer) {
    const ptr = av._malloc(bytes.length);
    if (!ptr) return { status: 413 };
    try {
        av.HEAPU8.set(bytes, ptr);
        const at = av._read_still(ptr, bytes.length, p.width, p.height, p.ways ?? 0) >>> 2;
        const [status, , , , originalWidth, originalHeight, width, height, pixels, colors, length] = av.HEAPU32.subarray(at, at + 11);
        if (status === 409) return readMovie(v, av, ptr, bytes.length, p, writer);
        if (status) return { status };
        const raw = { width, height, colors: av.HEAPU8.subarray(colors, colors + length) };
        return { ...convert(v, av.HEAPU8.subarray(pixels, pixels + width * height * 4), "rgba", p, raw), originalWidth, originalHeight };
    } finally {
        av._read_free();
        av._free(ptr);
    }
}

export function readHeic(v, lib, bytes, p) {
    // In front of the file, there is room for a Decoded, see heic.cpp.
    const ptr = lib._malloc(32 + bytes.length);
    if (!ptr) return { status: 413 };
    try {
        lib.HEAPU8.fill(0, ptr, ptr + 32);
        lib.HEAPU8.set(bytes, ptr + 32);
        const status = lib._heic_read(ptr + 32, bytes.length, ptr);
        if (status) return { status };
        const pos = ptr >>> 2;
        const [, pixels, width, height, colors, length] = lib.HEAPU32.subarray(pos, pos + 6);
        return convert(v, lib.HEAPU8.subarray(pixels, pixels + width * height * 4), "rgba", p, { width, height, colors: lib.HEAPU8.subarray(colors, colors + length) });
    } finally {
        lib._heic_release(ptr);
        lib._free(ptr);
    }
}
