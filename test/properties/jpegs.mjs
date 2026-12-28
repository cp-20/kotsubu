// JPEG files with samples instead of waves (T.81, annex H), in arithmetic coding, which no other program here writes. And how much a file with waves may lose.
import { readFileSync } from "node:fs";
import { bytes, segment } from "../../native/test/readers/writers/jpeg.mjs";

/** The samples of a block of n x n, whose levels and steps are in rows (T.81 A.3.3 and A.3.4). */
export function plainSamples(levels, steps, n, bits = 8) {
    const out = new Uint16Array(n * n), middle = 2 ** (bits - 1), most = 2 ** bits - 1;
    const wave = (at, k) => Math.cos((2 * (at % n) + 1) * k * Math.PI / (2 * n)) * (k ? 1 : Math.SQRT1_2) / 2;
    for (let y = 0; y < n; y++)
        for (let x = 0; x < n; x++) {
            let sum = 0;
            for (let v = 0; v < n; v++)
                for (let u = 0; u < n; u++)
                    sum += levels[8 * v + u] * steps[8 * v + u] * wave(x, u) * wave(y, v);
            out[n * y + x] = Math.min(most, Math.max(0, Math.floor(middle + sum + 0.5)));
        }
    return out;
}

// Table D.3 is the one of our reader. The tests of C code compare it with that of libjpeg.
const rates = [...readFileSync(new URL("../../native/jpeg-rare.h", import.meta.url), "utf8").matchAll(/\{ (0x[0-9a-f]{4}), (\d+), (\d+) \}/g)].map(all => all.slice(1).map(Number));

/** Decisions between 0 and 1 as bytes (annex D.1). The end of an interval is kept exactly, with as many digits as it takes. */
function coder() {
    let low = 0n, digits = 0n, range = 65536;
    const places = new Uint8Array(158);
    return {
        put(at, bit) {
            const state = places[at], [less, rare, common] = rates[state & 127], likely = state >> 7 === bit;
            range -= less;
            if (likely && range >= 32768) return;
            if (likely === range < less) low += BigInt(range), range = less;
            places[at] = state & 128 ^ (likely ? common : rare);
            for (; range < 32768; range *= 2) low *= 2n, digits++;
        },
        // The largest number inside of the interval that ends with zeros, which a reader adds by itself
        end() {
            const size = 16n + digits, more = (8n - size % 8n) % 8n, high = low + BigInt(range) - 1n >> 15n << 15n, text = ((high < low ? low : high) << more).toString(16).padStart(Number(size + more) / 4, "0");
            return Buffer.from([...Buffer.from(text, "hex")].flatMap(v => v === 255 ? [255, 0] : [v]));
        },
    };
}

/** Each plane of samples with 8 bits gets a scan of its own. H.1.2.3 says how a difference depends on those to the left and above. */
export function arithmeticFile(planes, w, h, predictor) {
    const names = planes.length === 1 ? [1] : [82, 71, 66], scans = planes.map((plane, k) => {
        const { put, end } = coder(), kinds = new Uint8Array(w * h);
        for (let i = 0; i < w * h; i++) {
            const x = i % w, a = plane[i - 1], b = plane[i - w], c = plane[i - w - 1];
            const near = i < w ? x ? a : 128 : !x ? b : [0, a, b, c, a + b - c, a + (b - c >> 1), b + (a - c >> 1), a + b >> 1][predictor], d = plane[i] - near;
            const above = i < w ? 0 : kinds[i - w], at = 20 * above + 4 * (x ? kinds[i - 1] : 0), size = Math.abs(d);
            put(at, +(d !== 0));
            if (!d) continue;
            put(at + 1, +(d < 0)), put(at + 2 + (d < 0), +(size > 1));
            kinds[i] = (size > 2 ? 3 : 1) + (d < 0);
            if (size === 1) continue;
            const high = 31 - Math.clz32(size - 1), start = above < 3 ? 100 : 129;
            for (let j = 0; j <= high; j++) put(start + j, +(j !== high));
            for (let j = high - 1; j >= 0; j--) put(start + high + 14, size - 1 >> j & 1);
        }
        return bytes(segment(0xda, 1, names[k], 0, predictor, 0, 0), end());
    });
    return bytes(255, 0xd8, segment(0xcb, 8, h >> 8, h & 255, w >> 8, w & 255, planes.length, names.flatMap(id => [id, 0x11, 0])), ...scans, 255, 0xd9);
}

// The steps of the standard for brightness at quality 50 (T.81, table K.1)
const standard = [16, 11, 10, 16, 24, 40, 51, 61, 12, 12, 14, 19, 26, 58, 60, 55, 14, 13, 16, 24, 40, 57, 69, 56, 14, 17, 22, 29, 51, 87, 80, 62, 18, 22, 37, 56, 68, 109, 103, 77, 24, 35, 55, 64, 81, 104, 113, 92, 49, 64, 78, 87, 103, 121, 120, 101, 72, 92, 95, 98, 112, 100, 103, 99];
const waves = Array.from({ length: 8 }, (_, k) => Float64Array.from({ length: 8 }, (_, x) => Math.cos((2 * x + 1) * k * Math.PI / 16) * (k ? 0.5 : Math.SQRT1_2 / 2)));
/** The waves of a square of 8 × 8 numbers, in rows */
function wavesOf(square) {
    const half = new Float64Array(64), out = new Float64Array(64);
    for (let y = 0; y < 8; y++) for (let k = 0; k < 8; k++) for (let x = 0; x < 8; x++) half[8 * y + k] += waves[k][x] * square[8 * y + x];
    for (let j = 0; j < 8; j++) for (let k = 0; k < 8; k++) for (let y = 0; y < 8; y++) out[8 * j + k] += waves[j][y] * half[8 * y + k];
    return out;
}
/** How many levels a square may change at this quality */
const allowance = quality => Math.max(1.5, 1 + (100 - quality) / 10);
/** How much brighter a square gets, where 1 is as much as it may, and below 0 if it gets darker */
export const change = (now, before, quality) => now.reduce((sum, v, i) => sum + v - before[i], 0) / 64 / allowance(quality);
/** Two numbers that a square may reach: how much brighter or darker it gets, and what its waves lose beyond half a step of the standard each, as the root of the mean of the squares.
 *  Both are the same number of levels: 1, and 0.1 more for each step of the quality below 100, but at least 1.5. The waves may lose 1.75 of these (allowance() in native/jpeg-writer.c). */
export function losses(now, before, quality) {
    const allowed = allowance(quality), was = wavesOf(before), off = wavesOf(now).map((v, i) => Math.abs(v - was[i]));
    const steps = standard.map(v => Math.min(255, Math.max(1, quality < 50 ? v * 50 / quality : v * (100 - quality) / 50)));
    return { mean: off[0] / 8 / allowed, waves: Math.sqrt(off.reduce((sum, v, i) => sum + Math.max(0, v - (i ? Math.min(Math.abs(was[i]), steps[i] / 2) : 0)) ** 2, 0) / 64) / (1.75 * allowed) };
}
