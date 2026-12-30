// AVIF files. The frames of an animation come from a reader, one after the other, and never
// go through another lossy codec.
import { join } from "./core.mjs";
import { mostFrameResults } from "./geometry.mjs";

// The number of the format for pixels, in core.mjs
const rgba = 4;

// A still picture. `planes` is 0 for RGBA pixels, 1 if there are
// planes with one color for 2 x 2 pixels, and 2 if they have a color for each one.
export function writeAvif(av, { colors = [], ...raw }, { quality, ways }) {
    const pixels = av._still_pixels(raw.width, raw.height, raw.planes, colors.length);
    if (!pixels) return { status: 413 };
    av.HEAPU8.set(raw.data, pixels);
    av.HEAPU8.set(colors, pixels + raw.data.length);
    const out = av._still_write(quality, ways), data = out && join(av, out >>> 2);
    av._still_free();
    return out ? { ...raw, data, kind: "avif" } : { status: 413 };
}

// Where the pieces of an Output are, whose words start at i, and how long they are. See output.h.
function* pieces(v, i) {
    for (let piece = v.HEAPU32[i] >>> 2; piece; piece = v.HEAPU32[piece] >>> 2) yield v.HEAPU32.subarray(piece + 1, piece + 3);
}

// Write an animation. `next()` gives each frame: how long it stays, and the `parts` of its pixels in the memory of `v`, or a `status`.
// The first one also tells `sides`: those of the result and of the source. It can have `colors`: the bytes that say what they mean.
// Later ones can say which `rows` are different from the last frame. Then all of the pixels are in one part. If nobody has counted the
// pixels of all frames yet, each one is a whole picture. The status is also 413 if there is a better format, see pick.mjs: for a transparent
// animation with `p.instead`, or for so many pixels that `p.refuses()` them.
function encodeMovie(v, av, p, { frames, loops, most, counted }, next) {
    let image, size, last;
    try {
        for (let i = 0; i < frames; i++) {
            const { status, ms, sides, parts, colors = [], rows = [0, image?.height] } = next();
            if (status) return { status };
            if (!i) {
                const [width, height, originalWidth, originalHeight] = sides, pixels = width * height;
                if (p.refuses?.(pixels * frames) || pixels > most || (!counted && pixels * frames > mostFrameResults) || !av._moving_start(width, height, p.quality, p.ways, frames, loops, colors.length, p.instead ? 1 : 0)) return { status: 413 };
                av.HEAPU8.set(colors, av._moving_colors());
                image = { width, height, originalWidth, originalHeight, frames };
                size = pixels * 4;
            }
            let to = av._moving_pixels();
            const end = to + size;
            if (i > 1 && rows[1] - rows[0] < image.height) {
                // The frame before the last one is there, so its rows that have changed since then are missing.
                const all = [rows, last].filter(([top, bottom]) => bottom > top), line = image.width * 4;
                const top = Math.min(...all.map(r => r[0])) * line, bottom = Math.max(...all.map(r => r[1])) * line;
                const [[start]] = parts;
                if (all.length) av.HEAPU8.set(v.HEAPU8.subarray(start + top, start + bottom), to + top);
                to = end;
            }
            else for (const [start, length] of parts) {
                if (length > end - to) return { status: 422 };
                av.HEAPU8.set(v.HEAPU8.subarray(start, start + length), to);
                to += length;
            }
            if (to !== end) return { status: 422 };
            if (!av._moving_add(ms, ...rows)) return { status: 413 };
            last = rows;
        }
        const out = av._moving_finish();
        return out ? { ...image, data: join(av, out >>> 2), kind: "avif", path: "general" } : { status: 413 };
    } finally {
        av._moving_free();
    }
}

// The same for frames that have to get smaller first. `reader.next()` gives their pixels: as `data`, or as the place `at` which they have in the memory of `v`.
export function resizeMovie(v, reader, p, av) {
    const { width, height, frames, orientation = 1 } = reader, size = width * height * 4;
    // Only the first frame needs them.
    let { colors = [] } = reader;
    function next() {
        // Every result is free again before the next one.
        v._free_output();
        const f = reader.next();
        if (f.status) return f;
        const all = size + colors.length, block = v._malloc(all);
        if (!block) return { status: 413 };
        if (f.data) v.HEAPU8.set(f.data, block);
        else v.HEAPU8.copyWithin(block, f.at, f.at + size);
        v.HEAPU8.set(colors, block + size);
        colors = [];
        // This frees the block, and returns a Result, see codec.c.
        const i = v._proxy_convert(block, all, p.width, p.height, p.quality, rgba | p.ways, width, height, orientation, frames > 1 ? 1 : 0, p.careful) >>> 2;
        const [status, ...sides] = v.HEAPU32.subarray(i, i + 5), [start, length] = v.HEAPU32.subarray(i + 13, i + 15);
        return status ? { status } : { ms: f.ms, sides, parts: pieces(v, i + 7), colors: v.HEAPU8.subarray(start, start + length) };
    }
    try {
        return encodeMovie(v, av, p, reader, next);
    } finally {
        v._free_output();
    }
}

export function nativeMovie(v, bytes, kind, p, av) {
    const [open, next, close] = kind === "gif"
        ? [v._gif_open, v._gif_next, v._gif_close]
        : [v._movie_open, v._movie_next, v._movie_close];
    // The module writes up to seven words to the start of this block. The file is behind them, and
    // stays there until the end of the handle.
    const ptr = v._malloc(32 + bytes.length);
    if (!ptr) return { status: 413 };
    let handle;
    try {
        v.HEAPU8.set(bytes, ptr + 32);
        handle = open(ptr + 32, bytes.length, p.width, p.height, ptr);
        const k = ptr >>> 2;
        if (!handle) return { status: v.HEAPU32[k] };
        const [width, height, frames, loops, w, h, orientation] = v.HEAPU32.subarray(k, k + 7), sides = [w, h, width, height];
        let i = 0;
        // The time, and pixels which are valid until the next call
        function read() {
            const at = next(handle, i++, ptr + 16), [ms, ...rows] = v.HEAPU32.subarray(k + 4, k + 7);
            return at ? { at, ms, rows } : { status: ms };
        }
        // A GIF file gives frames with the size of the result.
        if (kind === "gif") return encodeMovie(v, av, p, { frames, loops, counted: true }, () => {
            const f = read();
            return f.status ? f : { ...f, sides, parts: [[f.at, w * h * 4]] };
        });
        // Others have a color profile in the place of these sides.
        const colors = v.HEAPU8.slice(w, w + h);
        return resizeMovie(v, { width, height, frames, loops, orientation, colors, next: read }, p, av);
    } finally {
        if (handle) close(handle);
        v._free(ptr);
    }
}
