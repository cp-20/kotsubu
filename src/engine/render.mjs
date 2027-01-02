// Cold paths use independent Wasm memories. All views obtained from a
// decoder are consumed before advancing it, closing it or awaiting I/O.
import { animation, convert } from "./core.mjs";
import { boundsOf } from "./options.mjs";
import { resizeMovie } from "./sequence.mjs";
export { writeAvif } from "./sequence.mjs";

// With three modules, this many pixels of a frame are the most. Up to here, the one that writes needs at most 16 MiB.
const mostNextToWriter = 500000;

// An animation. Without `writer`, the module that writes AVIF files, the status is 409 if it's needed. With `p.measures`, no frame is read, and with
// `p.frame` only those up to this one, which becomes a still picture.
function readMovie(v, av, file, size, p, writer) {
    if (p.format === "avif" && !writer && p.frame === undefined) return { status: 409 };
    // The frames behind the one that somebody wants don't count.
    const at = av._read_movie(file, size, p.frame === undefined ? -1 : Math.min(p.frame, 1e9) + 1) >>> 2;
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
    if (p.frame !== undefined) {
        let frame;
        for (let i = 0; i < frames; i++) if ((frame = reader.next()).status) return frame;
        return convert(v, frame.data, "rgba", p, { width, height, colors: reader.colors });
    }
    return writer ? resizeMovie(v, reader, p, writer) : animation(v, reader, p);
}

/** A file from the AvifStill whose words begin after the one at `at` */
export function still(v, av, at, p) {
    const [, , , , originalWidth, originalHeight, width, height, pixels, colors, length, , , , moves] = av.HEAPU32.subarray(at, at + 15);
    const raw = { width, height, colors: av.HEAPU8.subarray(colors, colors + length) };
    return { ...convert(v, av.HEAPU8.subarray(pixels, pixels + width * height * 4), "rgba", p.place ? { ...p, place: true } : p, raw), originalWidth, originalHeight, moves: !!moves };
}

// A still picture becomes smaller at the same time, and so does the first frame of an animation if somebody only wants that. The module for HEIC files works in the same way.
export function readAvif(v, av, bytes, p, writer) {
    const ptr = av._malloc(bytes.length);
    if (!ptr) return { status: 413 };
    try {
        av.HEAPU8.set(bytes, ptr);
        const at = av._read_still(ptr, bytes.length, ...boundsOf(p), p.ways ?? 0, p.frame === 0 ? 1 : 0) >>> 2;
        const status = av.HEAPU32[at], moves = av.HEAPU32[at + 14];
        if (status === 409) return { ...readMovie(v, av, ptr, bytes.length, p, writer), moves: p.frame !== undefined };
        if (status) return { status, moves: !!moves };
        return still(v, av, at, p);
    } finally {
        av._read_free();
        av._free(ptr);
    }
}
