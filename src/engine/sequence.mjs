// AVIF files. The frames of an animation come from a reader, one after the other, and never
// go through another lossy codec.
import { convert, join } from "./core.mjs";
import { mostFrameResults } from "./geometry.mjs";
import { boundsOf, qualityOf } from "./options.mjs";
import { movieWays } from "./pick.mjs";

// The number of the format for pixels, in core.mjs
const rgba = 4;

// A still picture. `planes` is 0 for RGBA pixels, 1 if there are
// planes with one color for 2 x 2 pixels, and 2 if they have a color for each one.
export function writeAvif(av, { colors = [], ...raw }, p) {
    const pixels = av._still_pixels(raw.width, raw.height, raw.planes, colors.length);
    if (!pixels) return { status: 413 };
    av.HEAPU8.set(raw.data, pixels);
    av.HEAPU8.set(colors, pixels + raw.data.length);
    const out = av._still_write(qualityOf(p, raw), p.ways), data = out && join(av, out >>> 2);
    av._still_free();
    return out ? { ...raw, data, kind: "avif" } : { status: 413 };
}

// Where the pieces of an Output are, whose words start at i, and how long they are. See output.h.
function* pieces(v, i) {
    for (let piece = v.HEAPU32[i] >>> 2; piece; piece = v.HEAPU32[piece] >>> 2) yield v.HEAPU32.subarray(piece + 1, piece + 3);
}

// Write an animation. `next()` gives each frame: how long it stays, and the `parts` of its pixels in the memory of `v`, or a `status`.
// The first one also tells `sides`: those of the result and of the source. It can have `colors`: the bytes that say what they mean.
// Later ones can say which `rows` are different from the last frame. Then all of the pixels are in one part. `sums` are the pixels that all
// frames count together, before and after they are resized. Without them, each one is a whole picture. The status is also 413 if there is a better format, see pick.mjs: for a transparent
// animation with `p.instead`, or for so many pixels that `p.refuses()` them.
function encodeMovie(v, av, p, movie, next) {
    const writer = movieWriter(v, av, p, movie);
    try {
        for (let i = 0; i < movie.frames; i++) {
            const status = writer.add(next());
            if (status) return { status };
        }
        return writer.finish();
    } finally {
        av._moving_free();
    }
}

/** What encodeMovie() does with each frame. Afterwards, somebody has to call av._moving_free(). */
export function movieWriter(v, av, p, { frames, loops, most, sums }) {
    let image, size, last, i = 0;
    return {
        // Returns 0 or a status.
        add({ status, ms, sides, parts, colors = [], rows = [0, image?.height] }) {
            if (status) return status;
            if (!i) {
                const [width, height, originalWidth, originalHeight] = sides, pixels = width * height;
                const counted = sums ?? [originalWidth * originalHeight * frames, pixels * frames], ways = movieWays(p.ways, ...counted);
                if (p.refuses?.(pixels * frames, frames, ...counted) || pixels > most || (!sums && pixels * frames > mostFrameResults) || !av._moving_start(width, height, p.quality, ways, frames, loops, colors.length, p.instead ? 1 : 0)) return 413;
                av.HEAPU8.set(colors, av._moving_colors());
                image = { width, height, originalWidth, originalHeight, frames: 0 };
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
                if (length > end - to) return 422;
                av.HEAPU8.set(v.HEAPU8.subarray(start, start + length), to);
                to += length;
            }
            if (to !== end) return 422;
            const added = av._moving_add(ms, ...rows);
            if (!added) return 413;
            // With 2, the last frame got longer instead.
            if (added === 1) image.frames++;
            last = rows;
            i++;
            return 0;
        },
        finish() {
            const out = av._moving_finish();
            return out ? { ...image, data: join(av, out >>> 2), kind: "avif", path: "general" } : { status: 413 };
        },
    };
}

// The same for frames of another module, which have to get smaller first. `reader.next()` gives their pixels as `data`.
export function resizeMovie(v, reader, p, av) {
    const { width, height, frames } = reader, size = width * height * 4;
    // Only the first frame needs them.
    let { colors = [] } = reader;
    function next() {
        // Every result is free again before the next one.
        v._free_output();
        const f = reader.next();
        if (f.status) return f;
        const all = size + colors.length, block = v._malloc(all);
        if (!block) return { status: 413 };
        v.HEAPU8.set(f.data, block);
        v.HEAPU8.set(colors, block + size);
        colors = [];
        // This frees the block, and returns a Result, see codec.c.
        const i = v._proxy_convert(block, all, ...boundsOf(p), p.quality, rgba | p.ways, width, height, 1, frames > 1 ? 1 : 0, p.careful) >>> 2;
        const [status, ...sides] = v.HEAPU32.subarray(i, i + 5), [start, length] = v.HEAPU32.subarray(i + 13, i + 15);
        return status ? { status } : { ms: f.ms, sides, parts: pieces(v, i + 7), colors: v.HEAPU8.subarray(start, start + length) };
    }
    try {
        return encodeMovie(v, av, p, reader, next);
    } finally {
        v._free_output();
    }
}

// Open an animated GIF, WebP or PNG file, and call work() with the handle, the function for the next frame, the place of the numbers and what
// they say. This only looks at the headers of the frames.
function withMovie(v, bytes, kind, p, work) {
    const [open, next, close] = kind === "gif"
        ? [v._gif_open, v._gif_next, v._gif_close]
        : [v._movie_open, v._movie_next, v._movie_close];
    // The module writes up to ten words to the start of this block. The file is behind them, and
    // stays there until the end of the handle.
    const ptr = v._malloc(48 + bytes.length);
    if (!ptr) return { status: 413 };
    let handle;
    try {
        v.HEAPU8.set(bytes, ptr + 48);
        handle = open(ptr + 48, bytes.length, ...boundsOf(p), ptr, p.quality);
        const k = ptr >>> 2;
        return handle ? work(i => next(handle, i, ptr + 16), k + 4, v.HEAPU32.slice(k, k + 10)) : { status: v.HEAPU32[k] };
    } finally {
        if (handle) close(handle);
        v._free(ptr);
    }
}

// What the colors mean. Nobody uses the color profiles of GIF files.
const meaning = (v, kind, start, length) => kind === "gif" ? [] : v.HEAPU8.slice(start, start + length);

export const nativeMovie = (v, bytes, kind, p, av) => withMovie(v, bytes, kind, p, (next, words, [width, height, frames, loops, w, h, before, after, start, length]) => {
    const sides = [w, h, width, height];
    const colors = meaning(v, kind, start, length);
    let i = 0;
    // The frames have the size of the result. They are valid until the next call.
    return encodeMovie(v, av, p, { frames, loops, sums: [before, after] }, () => {
        const at = next(i++), [ms, ...rows] = v.HEAPU32.subarray(words, words + 3);
        return at ? { ms, rows, sides, colors, parts: [[at, w * h * 4]] } : { status: ms };
    });
});

/** One frame as a still picture, or the last one if there are fewer. All before it have to be drawn, too. */
export const nativeFrame = (v, bytes, kind, p, index) => withMovie(v, bytes, kind, p, (next, words, [originalWidth, originalHeight, frames, , width, height, , , start, length]) => {
    const colors = meaning(v, kind, start, length);
    let at;
    for (let i = 0; i < frames && i <= index; i++) if (!(at = next(i))) return { status: v.HEAPU32[words] };
    // The memory can move when it grows, so this needs a copy.
    return { ...convert(v, v.HEAPU8.slice(at, at + width * height * 4), "rgba", p.place ? { ...p, place: true } : p, { width, height, colors }), originalWidth, originalHeight };
});

/** The sides of an animation and how many frames it has. Its pixels aren't read. */
export const measureMovie = (v, bytes, kind, p) => withMovie(v, bytes, kind, p, (next, words, [originalWidth, originalHeight, frames]) => ({ originalWidth, originalHeight, frames }));
