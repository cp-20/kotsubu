// APNG and AVIF writers share a pull reader. Avoid an intermediate lossy
// codec and keep at most the current and previous uncompressed canvases.
import { convert } from "./core.mjs";

export function writeAvif(av, raw, quality) {
    return encodeAvif(av, raw, quality, 1, () => ({ data: raw.data, ms: 1 }));
}

function encodeAvif(av, image, q, loops, next) {
    const { width, height, frames } = image;
    const n = width * height * 4;
    const handle = av._av_writer(width, height, q, loops);
    if (!handle) return { status: 413 };
    let ptr;
    try {
        ptr = av._malloc(8 + n);
        if (!ptr) return { status: 413 };
        for (let i = 0; i < frames; i++) {
            const f = next();
            if (!f?.data || f.data.length !== n) return { status: f?.status || 422 };
            // libavif would turn a zero interval into a nonzero one.
            if (!f.ms && frames > 1) return { status: 409 };
            av.HEAPU8.set(f.data, ptr + 8);
            const status = av._av_push(handle, ptr + 8, f.ms);
            if (status) return { status };
        }
        const status = av._av_finish(handle, ptr);
        if (status) return { status };
        const out = av.HEAPU32[ptr >>> 2], len = av.HEAPU32[(ptr >>> 2) + 1];
        return { ...image, data: av.HEAPU8.slice(out, out + len), kind: "avif", path: "general" };
    } finally {
        av._av_writer_close(handle);
        if (ptr) av._free(ptr);
    }
}

let crcTable;
function chunk(type, data) {
    if (!crcTable) {
        crcTable = new Uint32Array(256);
        for (let n = 0; n < 256; n++) {
            let value = n;
            for (let k = 0; k < 8; k++)
                value = (value >>> 1) ^ (value & 1 ? 0xedb88320 : 0);
            crcTable[n] = value;
        }
    }
    const out = new Uint8Array(data.length + 12);
    const view = new DataView(out.buffer);
    view.setUint32(0, data.length);
    for (let i = 0; i < 4; i++) out[4 + i] = type.charCodeAt(i);
    out.set(data, 8);
    let value = -1;
    for (let i = 4; i < out.length - 4; i++) value = (value >>> 8) ^ crcTable[(value ^ out[i]) & 255];
    view.setUint32(out.length - 4, ~value);
    return out;
}

function tile(current, prev, w, h) {
    if (!prev) return { data: current, width: w, height: h, x: 0, y: 0 };
    const a = new Uint32Array(current.buffer, current.byteOffset, w * h);
    const b = new Uint32Array(prev.buffer, prev.byteOffset, w * h);
    let l = w, t = h, r = -1, bottom = -1;
    for (let y = 0; y < h; y++) {
        const offset = y * w;
        let x = 0;
        while (x < w && a[offset + x] === b[offset + x]) ++x;
        if (x === w) continue;
        t = Math.min(t, y);
        bottom = y;
        l = Math.min(l, x);
        let end = w - 1;
        while (end > x && a[offset + end] === b[offset + end]) --end;
        r = Math.max(r, end);
    }
    // Equal pictures are intentional holds and still get their own fcTL.
    if (r < 0) l = r = t = bottom = 0;
    const width = r - l + 1, height = bottom - t + 1;
    const data = new Uint32Array(width * height);
    for (let y = t; y <= bottom; y++)
        data.set(a.subarray(y * w + l, y * w + l + width), (y - t) * width);
    return { data: new Uint8Array(data.buffer), width, height, x: l, y: t };
}

function encodePng(v, image, loops, next) {
    const parts = [];
    const actl = new DataView(new ArrayBuffer(8));
    actl.setUint32(0, image.frames);
    actl.setUint32(4, loops);
    let seq = 0, previous, size = 33 + 20 + 12;
    for (let i = 0; i < image.frames; ++i) {
        const f = next();
        if (!f?.data) return { status: f?.status || 422 };
        const rect = tile(f.data, previous, image.width, image.height);
        previous = f.data;
        const { data, status } = convert(v, rect.data, "rgba",
            { format: "png-frame", width: 0, height: 0, quality: 100 }, 0, rect);
        if (status) return { status };
        if (!i) parts.push(data.slice(0, 33), chunk("acTL", new Uint8Array(actl.buffer)));
        // SOURCE replaces all changed pixels including transparent ones.
        // NONE leaves them in place for the next delta.
        const ctl = new DataView(new ArrayBuffer(26));
        ctl.setUint32(0, seq++);
        ctl.setUint32(4, rect.width);
        ctl.setUint32(8, rect.height);
        ctl.setUint32(12, rect.x);
        ctl.setUint32(16, rect.y);
        let a = f.ms, b = 1000;
        while (b) [a, b] = [b, a % b];
        if (f.ms / a > 65535) return { status: 409 };
        ctl.setUint16(20, f.ms / a);
        ctl.setUint16(22, 1000 / a);
        parts.push(chunk("fcTL", new Uint8Array(ctl.buffer)));
        size += 38;
        const view = new DataView(data.buffer, data.byteOffset, data.length);
        for (let pos = 33; pos + 12 <= data.length;) {
            const len = view.getUint32(pos);
            if (view.getUint32(pos + 4) === 0x49444154) {
                if (!i) parts.push(data.slice(pos, pos + len + 12));
                else {
                    const fd = new Uint8Array(len + 4);
                    new DataView(fd.buffer).setUint32(0, seq++);
                    fd.set(data.subarray(pos + 8, pos + 8 + len), 4);
                    parts.push(chunk("fdAT", fd));
                }
                size += parts.at(-1).length;
            }
            pos += len + 12;
        }
        if (size > 12 << 20) return { status: 413 };
    }
    parts.push(chunk("IEND", new Uint8Array()));
    const data = new Uint8Array(size);
    let offset = 0;
    for (const part of parts) {
        data.set(part, offset);
        offset += part.length;
    }
    return { ...image, data, kind: "png", path: "general" };
}

export function encodeMovie(v, reader, p, av) {
    if (!["avif", "png"].includes(p.format)) return { status: 409 };
    let initial;
    const pixels = { ...p, format: "rgba" };
    function resize() {
        const f = reader.next();
        if (!f) return { status: 422 };
        const out = convert(v, f.data, "rgba", pixels, 0, reader);
        out.ms = f.ms;
        return out;
    }
    initial = resize();
    if (!initial.data) return initial;
    const image = {
        width: initial.width, height: initial.height, frames: reader.frames,
        originalWidth: initial.originalWidth, originalHeight: initial.originalHeight,
    };
    if (image.width * image.height * image.frames > 16 << 20) return { status: 413 };
    function next() {
        if (!initial) return resize();
        const f = initial;
        initial = undefined;
        return f;
    }
    return p.format === "avif" ? encodeAvif(av, image, p.quality, reader.loops, next)
        : encodePng(v, image, reader.loops, next);
}

export function nativeMovie(v, bytes, kind, p, av) {
    const [open, next, close] = kind === "gif"
        ? [v._gif_open, v._gif_next, v._gif_close]
        : [v._wp_open, v._wp_next, v._wp_close];
    const ptr = v._malloc(32 + bytes.length);
    if (!ptr) return { status: 413 };
    let handle;
    try {
        v.HEAPU8.set(bytes, ptr + 32);
        handle = open(ptr + 32, bytes.length, p.width, p.height, ptr);
        if (!handle) return { status: 413 };
        const k = ptr >>> 2;
        const [width, height, frames, loops] = v.HEAPU32.subarray(k, k + 4);
        let i = 0;
        return encodeMovie(v, {
            width, height, frames, loops, orientation: kind === "webp" ? v.HEAPU32[k + 6] : 1,
            next() {
                const start = next(handle, i++, ptr + 16);
                if (!start) return;
                // GIF chooses a fixed-point area filter from the first
                // frame. In WebP this word holds the elapsed time instead.
                if (kind === "gif" && i === 1) this.kernel = v.HEAPU32[k + 5];
                // convert() uses the same heap and can detach the view.
                return { data: v.HEAPU8.slice(start, start + width * height * 4), ms: v.HEAPU32[k + 4] };
            },
        }, p, av);
    } finally {
        if (handle) close(handle);
        v._free(ptr);
    }
}
