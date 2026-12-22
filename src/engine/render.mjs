// Cold paths use independent Wasm memories. All views obtained from a
// decoder are consumed before advancing it, closing it or awaiting I/O.
import { animation, convert } from "./core.mjs";
import { encodeMovie } from "./sequence.mjs";
export { writeAvif } from "./sequence.mjs";

function readFrames(v, reader, p, budget, av) {
    if (reader.frames > 1) return p.format === "webp"
        ? animation(v, reader, p) : encodeMovie(v, reader, p, av);
    const frame = reader.next();
    if (!frame) return { status: 422 };
    return convert(v, frame.data, "rgba", p, budget, reader);
}

export function auxiliary(v, ext, data, kind, p, budget, vectorOnly = false, av, orientation = 1) {
    const type = { svg: 0, bmp: 1, png: 2 }[kind];
    const input = ext.alloc(data.length);
    if (!input) return { status: 413 };
    new Uint8Array(ext.memory.buffer, input, data.length).set(data);
    const mode = p.format === "json" ? 2 : Number(vectorOnly);
    const header = ext.open_image(input, data.length, type, p.width, p.height, mode);
    if (!header) return { status: 422 };
    try {
        const view = new Uint32Array(ext.memory.buffer, header, 11);
        const [width, height, frames, loops, , , svg, length, safe, originalWidth, originalHeight] = view;
        if (mode === 2) return width && height
            ? { width, height, frames, originalWidth, originalHeight } : { status: 422 };
        const vector = length ? new Uint8Array(ext.memory.buffer, svg, length).slice() : undefined;
        let output = { status: 415 };
        if (width && height && !vectorOnly) {
            output = readFrames(v, {
                width, height, frames, loops, orientation,
                next() {
                    if (!ext.next_image(header)) return;
                    const info = new Uint32Array(ext.memory.buffer, header, 6);
                    return { data: new Uint8Array(ext.memory.buffer, info[4], width * height * 4), ms: info[5] };
                },
            }, p, budget, av);
        }
        if (vector) {
            output.safe = !!safe;
            output.vector = vector;
        }
        return output;
    } finally {
        ext.close_image(header);
    }
}

export function readAvif(v, av, bytes, p, budget) {
    const ptr = av._malloc(24 + bytes.length);
    if (!ptr) return { status: 413 };
    let handle;
    try {
        av.HEAPU8.set(bytes, ptr + 24);
        handle = av._av_open(ptr + 24, bytes.length, ptr);
        if (!handle) return { status: 422 };
        const i = ptr >>> 2;
        const [width, height, frames, loops, pixels] = av.HEAPU32.subarray(i, i + 5);
        return readFrames(v, {
            width, height, frames, loops,
            next() {
                if (av._av_next(handle, ptr)) return;
                return {
                    data: av.HEAPU8.subarray(pixels, pixels + width * height * 4),
                    ms: av.HEAPU32[i + 5],
                };
            },
        }, p, budget, av);
    } finally {
        if (handle) av._av_close(handle);
        av._free(ptr);
    }
}

export function readHeic(v, lib, bytes, p, budget) {
    const ptr = lib._malloc(20 + bytes.length);
    if (!ptr) return { status: 413 };
    try {
        lib.HEAPU8.fill(0, ptr, ptr + 20);
        lib.HEAPU8.set(bytes, ptr + 20);
        const status = lib._heic_read(ptr + 20, bytes.length, ptr);
        if (status) return { status };
        const pos = ptr >>> 2;
        const [, plane, stride, width, height] = lib.HEAPU32.subarray(pos, pos + 5);
        const pixels = new Uint8Array(width * height * 4);
        for (let i = 0; i < height; i++) {
            const start = plane + stride * i;
            pixels.set(lib.HEAPU8.subarray(start, start + 4 * width), i * width * 4);
        }
        return convert(v, pixels, "rgba", p, budget, { width, height });
    } finally {
        lib._heic_release(ptr);
        lib._free(ptr);
    }
}
