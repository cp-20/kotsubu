// Scanned pages keep their letters when they get about 8 times smaller. A mean of each block of the JPEG file isn't enough for that.
import assert from "node:assert/strict";
import { test } from "node:test";
import sharp from "sharp";
import { convert } from "kotsubu";

const W = 1280, H = 1656;
/** Lines of strokes that look like small letters, on paper with a bit of noise */
function page() {
    let state = 7;
    const some = n => (state = Math.imul(state, 1103515245) + 12345 >>> 0, (state >>> 16) % n), pixels = Buffer.alloc(W * H);
    for (let i = 0; i < pixels.length; i++) pixels[i] = 250 + some(4);
    for (let top = 130; top < H - 130; top += 52) for (let left = 130, end = W - 130 - some(500); left < end; left += 13 + (some(5) ? 0 : 12)) {
        const upright = some(2), at = some(3) * 5, bar = (x, y, w, h) => { for (let r = 0; r < h; r++) pixels.fill(30, (top + y + r) * W + left + x, (top + y + r) * W + left + x + w); };
        bar(upright * 5, 0, 2, 14);
        bar(0, at, 8, 2);
    }
    return pixels;
}

test("letters on a scanned page stay sharp when it gets about 8 times smaller", async () => {
    const pixels = page(), raw = { width: W, height: H, channels: 1 };
    for (const [options, least] of [[{ quality: 85 }, 39], [{ quality: 85, progressive: true }, 39], [{ quality: 75 }, 39]]) {
        const file = await sharp(pixels, { raw }).jpeg(options).toBuffer();
        for (const height of [180, 200]) {
            const result = await convert(file, { format: "png", height }), { width } = result;
            const [wanted, found] = await Promise.all([sharp(pixels, { raw }).resize(width, height, { fit: "fill" }), sharp(Buffer.from(result.data))].map(s => s.toColourspace("b-w").removeAlpha().raw().toBuffer()));
            assert.equal(found.length, wanted.length);
            const error = found.reduce((sum, v, i) => sum + (v - wanted[i]) ** 2, 0) / found.length, near = 10 * Math.log10(255 ** 2 / error);
            assert(near > least, `${JSON.stringify(options)}, ${width} × ${height}: ${near.toFixed(1)} dB from an exact reduction`);
        }
    }
});
