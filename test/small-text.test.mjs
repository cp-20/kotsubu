// Recordings of screens with small letters. If each new pixel is a mean of only a few of the pixels that it covers, thin strokes
// disappear or get too dark, and nobody can read them any more.
import assert from "node:assert/strict";
import { test } from "node:test";
import { convert } from "kotsubu";
import sharp from "sharp";
import { record } from "./properties/ordinary.mjs";

const width = 360;
/** Gray levels of the picture below each new pixel: the mean of all, with only a part of those at the edges */
function means({ w, h, pixels }, W, H) {
    const across = new Float64Array(W * h), out = new Float64Array(W * H);
    const each = (from, to, i, add) => { for (let a = i * from / to, b = (i + 1) * from / to, j = Math.floor(a); j < Math.min(from, Math.ceil(b)); j++) add(j, (Math.min(b, j + 1) - Math.max(a, j)) * to / from); };
    for (let x = 0; x < W; x++) each(w, W, x, (j, part) => { for (let y = 0; y < h; y++) across[y * W + x] += part * light(pixels, 4 * (y * w + j)); });
    for (let y = 0; y < H; y++) each(h, H, y, (j, part) => { for (let x = 0; x < W; x++) out[y * W + x] += part * across[j * W + x]; });
    return out;
}
const light = (pixels, at) => 0.299 * pixels[at] + 0.587 * pixels[at + 1] + 0.114 * pixels[at + 2];
/** How far a picture is from the wanted one, compared with what there is to see: 0 is the same, and 1 is as wrong as a flat picture */
function lost(found, wanted) {
    const mean = wanted.reduce((a, b) => a + b) / wanted.length;
    return Math.sqrt(wanted.reduce((sum, v, i) => sum + (found[i] - v) ** 2, 0) / wanted.reduce((sum, v) => sum + (v - mean) ** 2, 0));
}
/** The first screen of a file */
async function screen(file) {
    const { data, info } = await sharp(file, { page: 0 }).toColourspace("srgb").ensureAlpha().raw().toBuffer({ resolveWithObject: true });
    return { w: info.width, h: info.height, pixels: data };
}

// Size of the letters, distance of the lines, letters of other colors, photos, hard edges
const windows = { "a window": { kind: "screen", w: 1280, h: 716, seed: 5, knobs: [0.25, 0.5, 0.5, 0, 0.3] }, "a page of black text": { kind: "text", w: 1000, h: 734, seed: 7, knobs: [0.4, 0.5, 0, 1, 0] },
    "a large window": { kind: "screen", w: 1913, h: 819, seed: 9, knobs: [0.3, 0.8, 0.2, 0, 1] } };
// What may be wrong. With two rows and columns for each new one, it was 0.18 to 0.35 in all of these.
// Without a quality, it depends on the guess of what the recording needs: a page of text gets less than 80, and has 0.12.
const ways = { "WebP at quality 80": [0.1, { format: "webp", quality: 80 }], "WebP without a quality": [0.13, { format: "webp" }], "WebP without losses": [0.02, { format: "webp", lossless: true }], PNG: [0.02, { format: "png" }], AVIF: [0.1, { format: "avif", quality: 80 }] };
for (const [name, picture] of Object.entries(windows)) test(`small letters stay when a recording of ${name} becomes smaller`, async () => {
    const count = 3, { w, h, frames } = record({ move: "typing", count, ...picture, knobs: [...picture.knobs, 0.2, 0.2, 0.2] });
    const file = await sharp(Buffer.concat(frames.map(f => Buffer.from(f.pixels.buffer))), { raw: { width: w, height: h * count, channels: 4, pageHeight: h } }).gif({ delay: Array(count).fill(100) }).toBuffer(), source = await screen(file);
    for (const [way, [most, options]] of Object.entries(ways)) {
        const result = await convert(file, { ...options, width });
        assert.equal(result.frames, count, way);
        // sharp finds no pictures in AVIF files with several of them.
        const { w, h, pixels } = await screen(options.format === "avif" ? (await convert(result.data, { format: "png" })).data : result.data);
        const part = lost(Float64Array.from({ length: w * h }, (_, i) => light(pixels, 4 * i)), means(source, w, h));
        assert.ok(part < most, `${way}: ${part.toFixed(3)} is wrong of what is there to see`);
    }
});

// Pages in JPEG files get twice as many samples where that helps. The reader only asks how many bytes the file has, so bytes behind its end turn
// that off, and change nothing else.
test("letters of a page in a JPEG file get more samples, but only where few are left", async () => {
    const [{ pixels }] = record({ move: "typing", count: 1, kind: "text", w: 480, h: 336, seed: 7, knobs: [0.4, 0.5, 0, 1, 0, 0.2, 0.2, 0.2] }).frames;
    const lines = await sharp(Buffer.from(pixels.buffer), { raw: { width: 480, height: 336, channels: 4 } }).png().toBuffer();
    const page = (width, height) => sharp({ create: { width, height, channels: 3, background: "white" } }).composite([{ input: lines, left: 160, top: 160 }]).jpeg({ quality: 60 }).toBuffer();
    // These sizes are 1.15 times smaller than an eighth, a quarter and half. Above 10 million pixels, nearly all files are photos.
    for (const [w, h, widths] of [[1448, 1000, { 158: true, 316: true, 632: false }], [3648, 2752, { 398: true, 796: false }]]) {
        const file = await page(w, h), longer = Buffer.concat([file, Buffer.alloc(w * h / 4)]), source = await screen(file);
        for (const [width, more] of Object.entries(widths)) {
            const [usual, result] = await Promise.all([longer, file].map(async f => { const { w, h, pixels } = await screen((await convert(f, { format: "webp", lossless: true, width: Number(width) })).data); return lost(Float64Array.from({ length: w * h }, (_, i) => light(pixels, 4 * i)), means(source, w, h)); }));
            if (more) assert.ok(result < 0.8 * usual, `${width} of ${w}: ${result.toFixed(3)} is wrong, and ${usual.toFixed(3)} with the usual samples`);
            else assert.equal(result, usual, `${width} of ${w} doesn't need more samples`);
        }
    }
});
