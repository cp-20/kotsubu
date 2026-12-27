// A still WebP file has losses, or none if that takes as few bytes. The writer guesses from some rows which one it has to write.
import assert from "node:assert/strict";
import { test } from "node:test";
import { deflateSync } from "node:zlib";
import sharp from "sharp";
import { convert } from "kotsubu";
import { chunk } from "./inputs.mjs";

/** A PNG file with color(x, y) = [red, green, blue, alpha] */
function picture(w, h, color) {
    const rows = Buffer.alloc((4 * w + 1) * h), head = Buffer.alloc(13);
    for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) rows.set(color(x, y), y * (4 * w + 1) + 4 * x + 1);
    head.writeUInt32BE(w); head.writeUInt32BE(h, 4); head.set([8, 6], 8);
    return Buffer.concat([Buffer.from("89504e470d0a1a0a", "hex"), chunk("IHDR", head), chunk("IDAT", deflateSync(rows)), chunk("IEND")]);
}

/** The chunk with the pixels */
function kind(file) {
    for (let at = 12; at < file.length; at += 8 + file.readUInt32LE(at + 4) + 1 & ~1) {
        const name = file.toString("latin1", at, at + 4);
        if (/^VP8[L ]$/.test(name)) return name === "VP8L" ? "lossless" : "lossy";
    }
}

const encode = async (file, quality) => Buffer.from((await convert(file, { format: "webp", quality })).data);
const pixels = file => sharp(file).ensureAlpha().raw().toBuffer();

// Discs with smooth edges on a flat background, so there are many colors, but nearly all pixels are like others
const shade = (x, y, alpha) => {
    const k = (Math.floor(x / 40) * 7 + Math.floor(y / 40) * 13) % 11, far = Math.hypot(x % 40 - 20, y % 40 - 20), inside = Math.max(0, Math.min(1, 16 - far));
    const disc = [20 * k, 230 - 17 * k, 60 + 9 * k];
    // Below Q100, transparent pixels lose their colors. Without any, all files are about the same pixels.
    if (alpha && Math.round(255 * inside) === 0) return [0, 0, 0, 0];
    return alpha ? [...disc, Math.round(255 * inside)] : [...disc.map(c => Math.round(c * inside + 245 * (1 - inside))), 255];
};
let seed = 5;
const noise = () => (seed = Math.imul(seed, 1103515245) + 12345 >>> 0) >>> 24;
const tile = Array.from({ length: 256 }, () => 100 + 4 * (noise() >> 4));
const wave = (x, y) => 128 + 60 * Math.sin(x / 23) * Math.cos(y / 31);

// Sizes with every row in the guess, with some of them, and those where a second file takes long
for (const [w, h] of [[32, 32], [100, 75], [360, 240], [640, 480], [1000, 900]]) {
    test(`${w} x ${h}: drawings lose nothing, photos and gradients do`, async () => {
        const cases = {
            "a drawing": ["lossless", (x, y) => shade(x, y)], "a transparent drawing": ["lossless", (x, y) => shade(x, y, true)],
            "a pattern": ["lossless", (x, y) => (x + y) % 4 < 2 ? [200, 30, 30, 255] : [30, 30, 200, 255]],
            // Nothing next to a pixel is like it, but the tiles repeat.
            "tiles": ["lossless", (x, y) => [...Array(3).fill(tile[y % 16 * 16 + x % 16]), 255]],
            "a photo": ["lossy", (x, y) => [0, 40, 80].map(k => wave(x + k, y) + noise() / 12).concat(255)],
            // It has fewer than 64 colors. They made it lossless once, with 25 times as many bytes.
            "a gradient": ["lossy", (x, y) => [...Array(3).fill(100 + Math.round((x / w + y / h) * 25 + noise() / 256)), 255]],
        };
        for (const [name, [wanted, color]] of Object.entries(cases)) {
            const file = picture(w, h, color), exact = await encode(file, 100);
            for (const quality of [75, 90, 99]) {
                const chosen = await encode(file, quality);
                assert.equal(kind(chosen), wanted, `${name}, quality ${quality}`);
                assert.ok(chosen.length <= exact.length, `${name}, quality ${quality}: ${chosen.length} bytes, and ${exact.length} without losses`);
                if (wanted === "lossless") assert.deepEqual(visible(await pixels(chosen)), visible(await pixels(file)), name);
            }
            assert.equal(kind(exact), "lossless");
        }
    });
}

test("small pictures with tiles or noise don't take more bytes than without losses", async () => {
    // Gradients can: the guess doesn't know how short they get without losses.
    const random = n => ((noise() << 8 | noise()) * n) >>> 16, kinds = { lossless: 0, lossy: 0 };
    for (let i = 0; i < 400; i++) {
        const w = 1 + random(64), h = 1 + random(Math.floor(2048 / w)), few = 1 + random(12), size = 2 + random(9), soft = 1 + random(30), tiles = i % 3 > 0;
        const colors = Array.from({ length: few }, () => [noise(), noise(), noise(), i % 4 === 0 ? noise() || 1 : 255]);
        const file = picture(w, h, (x, y) => tiles ? colors[(Math.floor(x / size) * 3 + Math.floor(y / size) * 5) % few] : colors[0].map((c, k) => k < 3 ? Math.min(255, c + random(soft)) : c));
        const exact = await encode(file, 100);
        for (const quality of [70, 85, 95]) {
            const chosen = await encode(file, quality), most = tiles ? exact.length : 1.05 * exact.length;
            assert.ok(chosen.length <= most, `${w} x ${h}, picture ${i}, quality ${quality}: ${chosen.length} bytes, and ${exact.length} without losses`);
            kinds[kind(chosen)]++;
        }
    }
    assert.ok(kinds.lossless > 50 && kinds.lossy > 50, JSON.stringify(kinds));
});

test("large and transparent drawings lose nothing", async () => {
    // Thin rings with six colors. The lossy file is nearly all alpha, which the guess leaves out. It has 30 times as many bytes.
    const ring = (x, y) => Math.round(255 * Math.max(0, Math.min(1, 1.5 - Math.abs(Math.hypot(x % 40 - 20, y % 40 - 20) - 15))));
    const file = picture(1000, 900, (x, y) => {
        const alpha = ring(x, y), part = Math.floor(x * 6 / 1000);
        return alpha ? [40 * part, 200 - 30 * part, 90 + 20 * part, alpha] : [0, 0, 0, 0];
    });
    assert.equal(kind(await encode(file, 80)), "lossless");
});

test("the files are compared when both are as short as they get", async () => {
    // The alpha repeats, which only the second try for the alpha of a lossy file sees. Before that, the lossy file is the larger one.
    // Without losses, few copies help, because the colors don't repeat.
    for (const [w, h] of [[200, 150], [390, 300]]) for (const period of [9, 16]) for (const levels of [2, 3]) for (const [block, contrast] of [[8, 12], [8, 40], [16, 40]]) {
        const alphas = Array.from({ length: period * period }, () => 255 - noise() % levels), across = Math.ceil(w / block);
        const colors = Array.from({ length: across * Math.ceil(h / block) }, () => [0, 1, 2].map(() => 100 + (noise() & 128 ? contrast : 0)));
        const file = picture(w, h, (x, y) => [...colors[Math.floor(y / block) * across + Math.floor(x / block)], alphas[y % period * period + x % period]]), exact = await encode(file, 100);
        for (const quality of [80, 90]) {
            const chosen = await encode(file, quality), what = `${w} x ${h}, period ${period}, ${levels} levels, blocks of ${block}, quality ${quality}`;
            assert.ok(chosen.length < 0.6 * exact.length, `${what}: ${chosen.length} bytes, and ${exact.length} without losses`);
        }
    }
});

// Each row of the guess could be one of the calm ones, or none of them. And nothing next to a pixel says that all of them repeat.
const color = i => Math.imul(i + 43, 0x9e3779b1) >>> 8, rgb = c => [c >> 16, c >> 8 & 255, c & 255, 255], gray = i => rgb(0x808080 + (color(i) & 0x070707));
const patterns = {
    "tiles": (x, y, p, q) => rgb(color(x % p + 64 * (y % q))),
    "soft tiles": (x, y, p) => gray(x % p + 64 * (y % p)),
    "calm rows": (x, y, p) => y % p ? gray(x + 5000 * y) : [128, 128, 128, 255],
    "calm last rows": (x, y, p) => (y + 1) % p ? gray(x + 5000 * y) : [128, 128, 128, 255],
    "calm columns": (x, y, p) => x % p ? gray(x + 5000 * y) : [128, 128, 128, 255],
    "rows that repeat": (x, y, p) => rgb(color(x + 5000 * (y % p))),
    "noisy rows": (x, y, p) => y % p ? [128, 128, 128, 255] : rgb(color(x + 5000 * y)),
};
// In the last size, the calm rows of a short period are just those that the guess compares.
for (const [w, h, longest = 64] of [[300, 300], [500, 500], [800, 700], [768, 768, 3]]) {
    test(`${w} x ${h}: patterns with any period take about as few bytes as the smaller of both files`, async () => {
        const periods = [2, 3, 5, 8, 17, 32, 64];
        for (const [name, at] of Object.entries(patterns)) for (const [i, p] of periods.entries()) if (p <= longest) {
            const file = picture(w, h, (x, y) => at(x, y, p, periods[(i + 3) % periods.length]));
            // A file from a JPEG picture always has losses.
            const [chosen, exact, lossy] = await Promise.all([encode(file, 90), encode(file, 100), sharp(file).jpeg({ quality: 100, chromaSubsampling: "4:4:4" }).toBuffer().then(jpeg => encode(jpeg, 90))]);
            assert.equal(kind(lossy), "lossy");
            const best = Math.min(exact.length, lossy.length);
            assert.ok(chosen.length <= 1.5 * best + 2000, `${name}, period ${p}: ${chosen.length} bytes, ${exact.length} without losses, ${lossy.length} with them`);
        }
    });
}

test("known: one noisy row in 64 takes 11 times as many bytes as it could", async () => {
    // The guess for a lossy file sees none of these rows. Of those in `patterns` above, in more sizes, this is the worst.
    const file = picture(1100, 800, (x, y) => patterns["noisy rows"](x, y, 64)), [chosen, exact] = await Promise.all([encode(file, 90), encode(file, 100)]);
    assert.ok(chosen.length <= 12 * exact.length, `${chosen.length} bytes, and ${exact.length} without losses`);
});

/** Without the colors that nobody sees */
function visible(data) {
    for (let i = 0; i < data.length; i += 4) if (!data[i + 3]) data.fill(0, i, i + 3);
    return data;
}

test("the same input always gives the same bytes", async () => {
    const file = picture(300, 200, (x, y) => shade(x, y, x > 150));
    assert.deepEqual(await encode(file, 80), await encode(file, 80));
});
