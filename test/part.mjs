// Which part of a picture `fit: "cover"` shows, as the documents say it
import { many } from "../native/test/readers/sources.mjs";

// The same as in native/proofs/Rules.lean
export const side = (w, h, x, y) => w * y <= h * x ? w : Math.max(1, Math.floor((2 * h * x + y) / (2 * y)));
export const upright = (o, w, h) => o >= 5 ? [h, w] : [w, h];

/** The part of a picture with these sides, before it is turned */
export function partOf(w, h, x, y, px, py, o) {
    const [W, H] = upright(o, w, h), a = side(W, H, x, y), b = side(H, W, y, x);
    const left = Math.floor((W - a) * px + 0.5), top = Math.floor((H - b) * py + 0.5), [pw, ph] = upright(o, a, b);
    // Orientations 2, 3, 7 and 8 mirror the rows of the file, and 3, 4, 6 and 7 the columns.
    const [u, v] = o >= 5 ? [top, left] : [left, top];
    return { x: [2, 3, 7, 8].includes(o) ? w - pw - u : u, y: [3, 4, 6, 7].includes(o) ? h - ph - v : v, w: pw, h: ph, a, b };
}

/** These pixels of a picture with w columns */
export const cut = (pixels, w, p) => Buffer.concat(many(p.h, i => pixels.subarray(4 * ((p.y + i) * w + p.x), 4 * ((p.y + i) * w + p.x + p.w))));
