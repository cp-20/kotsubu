// Which pictures need seconds, as far as somebody can know that before reading them: animations. On a server of ours, no still picture takes more than 0.2 s with
// 1000 pixels, but half of the GIF files above 1 MB take more than 0.7 s. Animated WebP, AVIF and PNG files take as long, for the same number of bytes.
import { identify } from "./policy.mjs";

// Most smaller ones take less than 0.1 s.
const LEAST = 256 << 10;
// Nobody has to look into these.
const still = /^image\/(jpe?g|hei[cf]|svg|bmp|tiff)/i, has = (bytes, name) => { const text = String.fromCharCode(...bytes.subarray(0, 1024)); return text.includes(name); };

/** If a file that starts with these bytes is an animation. A GIF file only tells at its end, so it always counts as one. */
export function moves(bytes) {
    const kind = identify(bytes);
    // The header of a WebP file has a bit for it. AVIF files have another brand, and PNG files a chunk with the number of frames in front of the first one.
    return kind === "gif" || kind === "webp" && has(bytes.subarray(12, 16), "VP8X") && (bytes[20] & 2) > 0 || kind === "avif" && has(bytes.subarray(8, 64), "avis") || kind === "png" && has(bytes, "acTL");
}

/** If the work for this source is long, and the source itself. `type` is its Content-Type. Only if that says too little, this waits for the first bytes. */
export async function long({ body, size, type = "" }) {
    if (size && size < LEAST || still.test(type)) return [false, body];
    if (!body.getReader) return [moves(body), body];
    if (/^image\/gif/i.test(type)) return [true, body];
    // A stream of the platform goes on without JavaScript then.
    const [start, all] = body.tee(), reader = start.getReader(), { value } = await reader.read().catch(() => ({}));
    reader.cancel().catch(() => {});
    return [!!value && moves(value), all];
}
