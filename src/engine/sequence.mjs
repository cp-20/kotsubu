// AVIF files. The frames of an animation come from a reader, one after the other, and never
// go through another lossy codec.
import { convert, join } from "./core.mjs";
import { mostFrameResults } from "./geometry.mjs";

// A still picture. `planes` is 0 for RGBA pixels, 1 if there are
// planes with one color for 2 x 2 pixels, and 2 if they have a color for each one.
export function writeAvif(av, raw, { quality, ways }) {
    const pixels = av._still_pixels(raw.width, raw.height, raw.planes);
    if (!pixels) return { status: 413 };
    av.HEAPU8.set(raw.data, pixels);
    const out = av._still_write(quality, ways), data = out && join(av, out >>> 2);
    av._still_free();
    return out ? { ...raw, data, kind: "avif" } : { status: 413 };
}

function encodeAvif(av, image, { quality, ways }, loops, next) {
    const { width, height, frames } = image;
    try {
        if (!av._moving_start(width, height, quality, ways, frames, loops)) return { status: 413 };
        for (let i = 0; i < frames; i++) {
            const f = next();
            if (f.data?.length !== width * height * 4) return { status: f.status || 422 };
            av.HEAPU8.set(f.data, av._moving_pixels());
            if (!av._moving_add(f.ms)) return { status: 413 };
        }
        const out = av._moving_finish();
        return out ? { ...image, data: join(av, out >>> 2), kind: "avif", path: "general" } : { status: 413 };
    } finally {
        av._moving_free();
    }
}

export function encodeMovie(v, reader, p, av) {
    let initial;
    const options = { ...p, format: "rgba" };
    function resize() {
        const f = reader.next();
        if (f.status) return f;
        const out = convert(v, f.data, "rgba", options, reader);
        out.ms = f.ms;
        return out;
    }
    initial = resize();
    if (!initial.data) return initial;
    const image = {
        width: initial.width, height: initial.height, frames: reader.frames,
        originalWidth: initial.originalWidth, originalHeight: initial.originalHeight,
    };
    const pixels = image.width * image.height;
    if (pixels > reader.most || pixels * image.frames > mostFrameResults) return { status: 413 };
    function next() {
        if (!initial) return resize();
        const f = initial;
        initial = undefined;
        return f;
    }
    return encodeAvif(av, image, p, reader.loops, next);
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
        const [width, height, frames, loops] = v.HEAPU32.subarray(k, k + 4);
        let i = 0;
        return encodeMovie(v, {
            width, height, frames, loops, orientation: kind === "gif" ? 1 : v.HEAPU32[k + 6],
            next() {
                // The time, and a canvas which is valid until the next call
                const start = next(handle, i++, ptr + 16);
                if (!start) return { status: v.HEAPU32[k + 4] };
                // convert() uses the same heap and can detach the view.
                return { data: v.HEAPU8.slice(start, start + width * height * 4), ms: v.HEAPU32[k + 4] };
            },
        }, p, av);
    } finally {
        if (handle) close(handle);
        v._free(ptr);
    }
}
