// A picture in which a single pixel isn't opaque, at each place that a loop can treat on its own: at the corners, where a row
// begins and ends, and where a vector, a tile or a macroblock does. A writer that forgets to look there takes the picture for an
// opaque one, and then this pixel changes. Random pictures almost never have only one.
import assert from "node:assert/strict";
import { test } from "node:test";
import sharp from "sharp";
import { convert } from "kotsubu";
import { apng } from "./inputs.mjs";
import { pngScreens, random } from "./screens.mjs";

// One color, a few, more than a palette has, gray, a gradient, and noise
const contents = {
    flat: () => 0x336699, few: (x, y) => [0xffffff, 0x000000, 0xcc2200][(x >> 2) + (y >> 1) * 5 & 3] ?? 0x0077cc, many: (x, y, w) => (y * w + x) % 512,
    gray: (x, y) => (x * 3 + y * 5 & 255) * 0x010101, gradient: (x, y, w, h) => (x * 255 / w | 0) << 16 | (y * 255 / h | 0) << 8 | 90, noise: (x, y, w, h, some) => some(1 << 24),
};
const sizes = [[1, 1], [2, 9], [5, 3], [16, 5], [17, 17], [33, 18], [35, 34], [67, 4]];
const placesOf = (w, h) => {
    const at = [0, 1, 2, 3, 4, 7, 8, 15, 16, 31, 32, w - 2, w - 1].flatMap(x => [0, 1, 15, 16, h - 1].filter(y => y < 3 || x < 2 || x > w - 3 || x === 15 || x === 16).map(y => [x, y]));
    return [...new Set(at.filter(([x, y]) => x >= 0 && x < w && y >= 0 && y < h).map(([x, y]) => y * w + x))];
};
/** Each picture with the place and the alpha of its pixel */
function* pictures(all = sizes) {
    const some = random(1);
    for (const [w, h] of all) for (const [kind, color] of Object.entries(contents)) {
        const pixels = Buffer.alloc(4 * w * h);
        for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
            const c = color(x, y, w, h, some);
            pixels.set([c >> 16 & 255, c >> 8 & 255, c & 255, 255], 4 * (y * w + x));
        }
        let turn = 0;
        for (const place of placesOf(w, h)) {
            const own = Buffer.from(pixels), alpha = [0, 1, 254, 0, 128][turn++ % 5];
            own[4 * place + 3] = alpha;
            yield { w, h, pixels: own, place, alpha, name: `${kind}, ${w} × ${h}, alpha ${alpha} at (${place % w}, ${Math.floor(place / w)})` };
        }
    }
}
const still = (w, h, pixels) => sharp(pixels, { raw: { width: w, height: h, channels: 4 } }).png({ compressionLevel: 1 }).toBuffer();
/** What people see: colors don't count if alpha is 0. */
const seen = pixels => {
    const all = Buffer.from(pixels);
    for (let i = 0; i < all.length; i += 4) if (!all[i + 3]) all.fill(0, i, i + 4);
    return all;
};
const alphas = pixels => pixels.filter((_, i) => i % 4 === 3);
const other = async (data, options) => (await sharp(Buffer.from(data), options).ensureAlpha().raw().toBuffer());
const own = async data => Buffer.concat(pngScreens((await convert(data, { format: "png" })).data));
/** Convert several at once. */
async function each(all, job) {
    const list = [...all];
    await Promise.all(Array.from({ length: 8 }, async () => { for (let one; (one = list.pop());) await job(one); }));
}

test("a still picture keeps its only pixel that isn't opaque", () => each(pictures(), async ({ w, h, pixels, name }) => {
    const file = await still(w, h, pixels), wanted = seen(pixels);
    for (const [kind, options] of Object.entries({ png: { format: "png" }, lossless: { format: "webp", quality: 100 }, lossy: { format: "webp", quality: 80 } })) {
        const { data } = await convert(file, options);
        for (const [reader, shown] of Object.entries({ libraries: await other(data), "own reader": await own(data) })) {
            assert(alphas(shown).equals(alphas(wanted)), `${kind}, ${reader}: ${name}`);
            if (kind !== "lossy") assert(seen(shown).equals(wanted), `${kind}, ${reader}: ${name}`);
        }
    }
}));

test("an animation keeps the only pixel of a frame that isn't opaque", () => each(pictures(sizes.slice(1)), async ({ w, h, pixels, place, name }) => {
    // The next frame is another picture that is opaque there, but not on the other side.
    const next = Buffer.from(pixels.map((v, i) => i % 4 === 3 ? 255 : v ^ 85));
    next[4 * (w * h - 1 - place) + 3] = 0;
    const file = apng(w, h, [pixels, next], [[1, 10], [1, 10]], 0), wanted = [pixels, next].map(seen);
    for (const [kind, options] of Object.entries({ png: { format: "png" }, lossless: { format: "webp", quality: 100 }, lossy: { format: "webp", quality: 80 } })) {
        const { data } = await convert(file, options), readers = { "own reader": await own(data) };
        if (kind !== "png") readers.libraries = await other(data, { animated: true });
        for (const [reader, shown] of Object.entries(readers)) for (const i of [0, 1]) {
            const screen = shown.subarray(4 * w * h * i, 4 * w * h * (i + 1));
            assert(alphas(screen).equals(alphas(wanted[i])), `${kind}, ${reader}, frame ${i}: ${name}`);
            if (kind !== "lossy") assert(seen(screen).equals(wanted[i]), `${kind}, ${reader}, frame ${i}: ${name}`);
        }
    }
}));

test("a smaller picture isn't opaque where this pixel was", () => each(pictures([[4, 6], [32, 10], [34, 34], [66, 6]]), async ({ w, h, pixels, place, alpha, name }) => {
    if (alpha > 1) return; // A small difference can vanish.
    const file = await still(w, h, pixels), x = place % w >> 1, y = Math.floor(place / w) >> 1;
    for (const options of [{ format: "png" }, { format: "webp", quality: 100 }, { format: "webp", quality: 80 }]) {
        const all = alphas(await other((await convert(file, { ...options, width: w / 2 })).data));
        assert(all[y * (w / 2) + x] < 255, `${JSON.stringify(options)}: ${name}`);
        all.forEach((a, i) => assert(a === 255 || Math.abs(i % (w / 2) - x) < 4 && Math.abs(Math.floor(i / (w / 2)) - y) < 4, `${JSON.stringify(options)}: more than the pixel is transparent: ${name}`));
    }
}));

test("a JPEG file is white where this pixel was transparent", () => each(pictures(sizes.filter(([w]) => w > 4)), async ({ w, h, pixels, place, alpha, name }) => {
    if (alpha) return;
    const white = Buffer.from(pixels).fill(255, 4 * place, 4 * place + 4);
    for (const format of ["jpeg", "baseline-jpeg"]) {
        const [a, b] = await Promise.all([pixels, white].map(async p => other((await convert(await still(w, h, p), { format, quality: 90 })).data)));
        assert(a.equals(b), `${format}: ${name}`);
    }
}));
