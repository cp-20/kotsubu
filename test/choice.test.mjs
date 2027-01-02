// A still WebP file has losses, or none if that takes as few bytes. The writer guesses from some rows which one it has to write.
import assert from "node:assert/strict";
import { test } from "node:test";
import sharp from "sharp";
import { convert as convertGiven } from "kotsubu";
import { cases, frames, gradients, picture } from "./mixed.mjs";
import { profileOf } from "./properties/files.mjs";
import { wide } from "../native/test/wide.mjs";
const convert = wide(convertGiven);

/** The chunk with the pixels */
function kind(file) {
    for (let at = 12; at < file.length; at += 8 + file.readUInt32LE(at + 4) + 1 & ~1) {
        const name = file.toString("latin1", at, at + 4);
        if (/^VP8[L ]$/.test(name)) return name === "VP8L" ? "lossless" : "lossy";
    }
}

/** The guess for a lossy file depends on the quality, so every example of this file has to be right at both of these. The limits
 * that depend on it once moved only at 80, and the examples were at 90. */
const qualities = [80, 90];
/** The default file isn't much larger than the smaller one of both kinds. */
async function nearBest(name, file) {
    const size = async (quality, lossless) => (await convert(file, { format: "webp", quality, lossless })).data.length, exact = await size(90, true);
    for (const quality of qualities) {
        const [chosen, lossy] = await Promise.all([size(quality, "auto"), size(quality, false)]);
        assert.ok(chosen <= 1.5 * Math.min(exact, lossy) + 2000, `${name}, quality ${quality}: ${chosen} bytes, ${exact} without losses, ${lossy} with them`);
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

// How many pixels of a lossless file with fewer colors are different. No pixel moves by more than 6 levels, as one sees it in front of black or white, and alpha never
// from or to 0 and 255.
const changes = (a, b, name) => {
    let changed = 0;
    for (let i = 0; i < a.length; i += 4) {
        if (a[i + 3] % 255 === 0 || b[i + 3] % 255 === 0) assert.equal(b[i + 3], a[i + 3], name);
        for (let c = 0; c < 3; c++) for (const ground of [0, 255]) assert.ok(Math.abs((a[i + c] - ground) * a[i + 3] - (b[i + c] - ground) * b[i + 3]) <= 6 * 255, name);
        changed += a.compare(b, i, i + 4, i, i + 4) !== 0;
    }
    return changed;
};

// Sizes with every row in the guess, with some of them, and those where a second file takes long
for (const [w, h] of [[32, 32], [100, 75], [360, 240], [640, 480], [1000, 900]]) {
    test(`${w} x ${h}: drawings stay sharp, photos and gradients get losses`, async () => {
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
            for (const quality of [75, ...qualities, 99]) {
                const chosen = await encode(file, quality);
                assert.equal(kind(chosen), wanted, `${name}, quality ${quality}`);
                // Fewer colors are chosen by a guess, without making the exact file.
                assert.ok(chosen.length <= 1.04 * exact.length, `${name}, quality ${quality}: ${chosen.length} bytes, and ${exact.length} without losses`);
                if (wanted !== "lossless") continue;
                const a = Buffer.from(visible(await pixels(file))), changed = changes(a, Buffer.from(visible(await pixels(chosen))), `${name}, quality ${quality}`);
                // Only edges in colors of their own become like others.
                assert.ok(changed <= (name.includes("drawing") ? a.length / 4 / 5 : 0), `${name}, quality ${quality}: ${changed} pixels`);
            }
            assert.equal(kind(exact), "lossless");
        }
    });
}

test("a lossless file with fewer colors replaces a larger one, with losses or without", async () => {
    let shorter = 0;
    // Lines and discs with soft edges, each in its own color
    const hash = (a, b) => (Math.imul(a * 374761393 + b * 668265263 | 0, 1274126177) >>> 8) % 256, side = 40;
    const draw = (x, y) => {
        const n = Math.floor(x / side) * 31 + Math.floor(y / side) * 17, a = 2.4 * n, i = x % side - side / 2, j = y % side - side / 2, far = Math.hypot(i, j);
        const inside = far < side / 2 - 1 ? Math.max(0, Math.min(1, n % 2 ? 1.5 - Math.abs(i * Math.cos(a) + j * Math.sin(a)) : side / 3 - far)) : 0, ink = [1, 2, 3].map(k => hash(n, k) >> 1);
        return [...ink.map(c => Math.round(c * inside + 250 * (1 - inside))), 255];
    };
    for (const [w, h] of [[240, 160], [400, 300]]) for (const quality of qualities) {
        const file = picture(w, h, draw), make = async lossless => Buffer.from((await convert(file, { quality, lossless })).data);
        const [chosen, lossy, exact] = await Promise.all(["auto", false, true].map(make)), name = `${w} x ${h}, quality ${quality}`;
        assert.equal(kind(chosen), "lossless", name);
        assert.ok(chosen.length < lossy.length && chosen.length <= exact.length, `${name}: ${chosen.length} bytes, ${lossy.length} with losses and ${exact.length} without`);
        if (chosen.length === exact.length) continue;
        shorter += exact.length < lossy.length;
        const a = await pixels(exact), changed = changes(a, await pixels(chosen), name);
        assert.ok(changed > 0 && changed < a.length / 4 / 5, `${name}: ${changed} pixels`);
        // Quality 100 is a promise.
        assert.deepEqual(await pixels(await encode(file, 100)), a);
    }
    assert.ok(shorter > 0, "no file without losses was shorter than the lossy one");
});

test("small pictures with tiles or noise don't take more bytes than without losses", async () => {
    // Gradients can: the guess doesn't know how short they get without losses.
    const random = n => ((noise() << 8 | noise()) * n) >>> 16, kinds = { lossless: 0, lossy: 0 };
    for (let i = 0; i < 400; i++) {
        const w = 1 + random(64), h = 1 + random(Math.floor(2048 / w)), few = 1 + random(12), size = 2 + random(9), soft = 1 + random(30), tiles = i % 3 > 0;
        const colors = Array.from({ length: few }, () => [noise(), noise(), noise(), i % 4 === 0 ? noise() || 1 : 255]);
        const file = picture(w, h, (x, y) => tiles ? colors[(Math.floor(x / size) * 3 + Math.floor(y / size) * 5) % few] : colors[0].map((c, k) => k < 3 ? Math.min(255, c + random(soft)) : c));
        const exact = await encode(file, 100);
        for (const quality of [70, ...qualities, 95]) {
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
    for (const quality of qualities) assert.equal(kind(await encode(file, quality)), "lossless");
});

test("the files are compared when both are as short as they get", async () => {
    // The alpha repeats, which only the second try for the alpha of a lossy file sees. Before that, the lossy file is the larger one.
    // Without losses, few copies help, because the colors don't repeat.
    for (const [w, h] of [[200, 150], [390, 300]]) for (const period of [9, 16]) for (const levels of [2, 3]) for (const [block, contrast] of [[8, 12], [8, 40], [16, 40]]) {
        const alphas = Array.from({ length: period * period }, () => 255 - noise() % levels), across = Math.ceil(w / block);
        const colors = Array.from({ length: across * Math.ceil(h / block) }, () => [0, 1, 2].map(() => 100 + (noise() & 128 ? contrast : 0)));
        const file = picture(w, h, (x, y) => [...colors[Math.floor(y / block) * across + Math.floor(x / block)], alphas[y % period * period + x % period]]), exact = await encode(file, 100);
        for (const quality of qualities) {
            const chosen = await encode(file, quality), what = `${w} x ${h}, period ${period}, ${levels} levels, blocks of ${block}, quality ${quality}`;
            assert.ok(chosen.length < 0.7 * exact.length, `${what}: ${chosen.length} bytes, and ${exact.length} without losses`);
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
            await nearBest(`${name}, period ${p}`, file);
        }
    });
}

// Some rows tell nothing about the others here. A heading above a table once took four times as many bytes as with losses. Of 298 public
// drawings and screenshots, the worst takes 1.52 times as many bytes as the smaller file, or 3,000 more.
for (const [w, h] of [[360, 240], [512, 512], [800, 640]])
    test(`${w} x ${h}: pictures with unlike parts take about as few bytes as the smaller of both files`, async () => {
        for (const { name, file } of [...cases(w, h), ...frames(w, h, 18)]) await nearBest(name, file);
    });

test("large gradients with text take about as few bytes as the smaller of both files", async () => {
    for (const { name, file } of gradients()) await nearBest(name, file);
});

test("gradients along the rows and columns lose nothing, also with lines", async () => {
    // Red follows the columns, and green the rows. The guesses only see many new colors.
    const cards = {
        "nothing": () => null, "lines": (x, y) => y % 32 === 17 && [15, 23, 42, 255], "a grid": (x, y) => (x % 60 === 0 || y % 32 === 0) && [255, 255, 255, 255],
    };
    const colors = { blue: (a, b) => [32 + 120 * a, 70 + 140 * b, 200, 255], pink: (a, b) => [115 + 130 * a, 203 - 100 * b, 245, 255] };
    for (const [w, h] of [[360, 240], [500, 500], [640, 480], [1000, 400]]) for (const [name, card] of Object.entries(cards)) for (const [ink, color] of Object.entries(colors)) {
        const file = picture(w, h, (x, y) => card(x, y) || color(x / (w - 1), y / (h - 1)).map(Math.round)), exact = await encode(file, 100);
        for (const quality of qualities) {
            const chosen = await encode(file, quality), what = `${ink}, ${w} x ${h}, with ${name}, quality ${quality}`;
            assert.equal(kind(chosen), "lossless", what);
            // The search for copies that takes the most time only runs at quality 100.
            assert.ok(chosen.length <= 1.02 * exact.length, `${what}: ${chosen.length} bytes, and ${exact.length} without losses`);
        }
    }
});

test("a fine grid on a gradient takes about as few bytes as the smaller of both files", async () => {
    // Both guesses are far off.
    for (const [w, h] of [[1000, 501], [640, 480]]) await nearBest(`${w} x ${h}`, picture(w, h, (x, y) => x % 24 === 0 || y % 16 === 0 ? [230, 230, 235, 255] : [32 + 120 * x / (w - 1), 70 + 140 * y / (h - 1), 200, 255].map(Math.round)));
});

test("gradients that are slanted by 45 degrees lose nothing, also below a card", async () => {
    // As in linear-gradient(135deg, ...) and (45deg, ...). Each row is the one above, moved by a pixel. They once took up to six times as many bytes.
    const colors = { blue: [[30, 60, 160], [120, 200, 250]], sunset: [[250, 90, 60], [90, 30, 120]], gray: [[240, 240, 245], [200, 205, 215]] };
    for (const [name, [from, to]] of Object.entries(colors)) for (const [w, h] of [[500, 500], [1000, 400]]) for (const angle of [135, 45]) for (const card of [false, true]) {
        const file = picture(w, h, (x, y) => {
            if (card && x > 0.2 * w && x < 0.8 * w && y > 0.25 * h && y < 0.75 * h) return y % 30 < 12 && x % 9 < 5 ? [40, 44, 52, 255] : [255, 255, 255, 255];
            const t = (x + (angle === 135 ? y : h - 1 - y)) / (w + h - 2);
            return [...from.map((c, i) => Math.round(c + (to[i] - c) * t)), 255];
        });
        const [exact, ...chosen] = await Promise.all([100, ...qualities].map(quality => encode(file, quality)));
        // The search for copies that takes the most time finds a few more, but only runs at quality 100.
        for (const data of chosen) assert.ok(data.length <= 1.02 * exact.length, `${name}, ${w} x ${h}, ${angle}${card ? " with a card" : ""}: ${data.length} bytes, and ${exact.length} without losses`);
    }
});

test("known: one noisy row in 64 takes 11 times as many bytes as it could", async () => {
    // The guess for a lossy file sees none of these rows. Of those in `patterns` above, in more sizes, this is the worst.
    const file = picture(1100, 800, (x, y) => patterns["noisy rows"](x, y, 64)), exact = await encode(file, 100);
    for (const chosen of await Promise.all(qualities.map(quality => encode(file, quality)))) assert.ok(chosen.length <= 12 * exact.length, `${chosen.length} bytes, and ${exact.length} without losses`);
});

/** Without the colors that nobody sees */
function visible(data) {
    for (let i = 0; i < data.length; i += 4) if (!data[i + 3]) data.fill(0, i, i + 3);
    return data;
}

test("the same input always gives the same bytes", async () => {
    const file = picture(300, 200, (x, y) => shade(x, y, x > 150));
    for (const quality of qualities) assert.deepEqual(await encode(file, quality), await encode(file, quality));
});

test("a color profile doesn't change which file is smaller", async () => {
    // A lossless file gets a longer header for the profile, which a lossy one with alpha has anyway. Without counting it, 81 of these files
    // were up to 18 bytes too large. A few others are larger because the writer only guesses the size of the lossy one. If alpha has moved there, a lossless one
    // may be a bit larger: see lossless_wins() in native/webp-choice.h.
    const alpha = async file => sharp(Buffer.from(file)).ensureAlpha().extractChannel(3).raw().toBuffer();
    const profile = profileOf(0), random = n => ((noise() << 8 | noise()) * n) >>> 16, larger = [];
    let close = 0;
    for (let i = 0; i < 600; i++) {
        const w = 8 + random(40), h = 8 + random(40), ink = [random(256), random(256), random(256)], steps = 1 + random(12), wide = 2 + random(20);
        const file = picture(w, h, (x, y) => { const a = Math.min(255, Math.max(0, Math.round((wide - Math.hypot(x - w / 2, y - h / 2)) * 256 / steps))); return a ? [...ink.map(c => c ^ x * y % 4), a] : [0, 0, 0, 0]; }, profile);
        const before = await alpha(file);
        for (const quality of qualities) {
            const files = (await Promise.all(["auto", false].map(lossless => convert(file, { quality, lossless })))).map(r => r.data), [chosen, lossy] = files.map(data => data.length);
            const after = await alpha(files[1]), moved = after.reduce((sum, a, k) => sum + (a !== before[k]), 0), most = lossy + Math.min(lossy >> 4, moved >> 2);
            if (chosen > most && chosen <= most + 18) larger.push(`picture ${i}, ${w} x ${h}, quality ${quality}: ${chosen} bytes, and ${lossy} with losses`);
            close += Math.abs(chosen - lossy) <= 40;
        }
    }
    assert.ok(close > 100, `Only ${close} pictures have two files of about the same size`);
    assert.ok(larger.length <= 12, `${larger.length} files are larger, such as ${larger[0]}`);
});
