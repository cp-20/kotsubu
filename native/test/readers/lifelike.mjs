// Pictures as people have them: photos, screenshots, charts, stamps and gradients, but small and from random numbers. Colors are { w, h, pixels }
// as in test/properties/pictures.mjs, words with red in the lowest byte and alpha in the highest one. All numbers come from `chance` in sources.mjs.
const clamp = v => v < 0 ? 0 : v > 255 ? 255 : Math.round(v), word = ([r, g, b], a = 255) => (clamp(r) | clamp(g) << 8 | clamp(b) << 16 | clamp(a) << 24) >>> 0;
const smooth = t => t * t * (3 - 2 * t), mix = (a, b, t) => a + (b - a) * t;

/** Red, green, blue and alpha of each pixel, on which one can paint */
function sheet(w, h, color = [255, 255, 255], alpha = 255) {
    const all = Array.from({ length: w * h }, () => [...color, alpha]);
    /** covered(x, y): how much of a pixel is painted, from 0 to 1. color: a list, or a function of the place */
    const paint = (color, covered, [x0, y0, x1, y1] = [0, 0, w, h]) => {
        for (let y = Math.max(0, Math.floor(y0)); y < Math.min(h, y1); y++) for (let x = Math.max(0, Math.floor(x0)); x < Math.min(w, x1); x++) {
            const part = Math.min(1, Math.max(0, covered(x, y)));
            if (!part) continue;
            const p = all[y * w + x], c = typeof color === "function" ? color(x, y) : color, under = p[3] / 255, sum = part + under * (1 - part);
            for (let k = 0; k < 3; k++) p[k] = (c[k] * part + p[k] * under * (1 - part)) / sum;
            p[3] = 255 * sum;
        }
    };
    return { w, h, all, paint, finish: () => ({ w, h, pixels: Uint32Array.from(all, ([r, g, b, a]) => word([r, g, b], a)) }) };
}
const box = (x0, y0, x1, y1) => [(x, y) => +(x >= x0 && x < x1 && y >= y0 && y < y1), [x0, y0, x1, y1]];
const disc = (x0, y0, r) => [(x, y) => r + 0.5 - Math.hypot(x + 0.5 - x0, y + 0.5 - y0), [x0 - r - 1, y0 - r - 1, x0 + r + 2, y0 + r + 2]];
const line = (x0, y0, x1, y1, wide) => [(x, y) => {
    const [a, b] = [x1 - x0, y1 - y0], t = Math.min(1, Math.max(0, ((x + 0.5 - x0) * a + (y + 0.5 - y0) * b) / (a * a + b * b || 1)));
    return wide / 2 + 0.5 - Math.hypot(x + 0.5 - x0 - t * a, y + 0.5 - y0 - t * b);
}, [Math.min(x0, x1) - wide, Math.min(y0, y1) - wide, Math.max(x0, x1) + wide + 1, Math.max(y0, y1) + wide + 1]];

/** Noise with neighbors that are alike, in cells of this size: from -1 to 1 */
function cloud({ some }, size) {
    const seed = some(2 ** 30), at = (x, y) => (Math.imul(Math.imul(x, 374761393) + Math.imul(y, 668265263) + seed ^ 0x5bd1e995, 1274126177) >>> 8) / 2 ** 23 - 1;
    return (x, y) => { const [a, b] = [x / size, y / size], [i, j] = [Math.floor(a), Math.floor(b)], [u, v] = [smooth(a - i), smooth(b - j)]; return mix(mix(at(i, j), at(i + 1, j), u), mix(at(i, j + 1), at(i + 1, j + 1), u), v); };
}
const strong = [[255, 0, 0], [0, 0, 255], [0, 160, 0], [230, 0, 120], [255, 140, 0], [0, 150, 220], [120, 0, 200], [255, 220, 0], [220, 30, 30], [0, 90, 200]];

function photo(random, w, h) {
    const { one, some, often, between } = random, base = [between(30, 220), between(30, 220), between(30, 220)], fine = one([0.2, 0.5, 1]), grain = one([0, 1, 2, 4, 9]);
    const waves = [64, 32, 16, 8, 4, 2].map((size, i) => [cloud(random, size), cloud(random, size), 60 / (1 + i) * (i > 2 ? fine : 1)]), s = sheet(w, h);
    s.paint((x, y) => { let light = 0, tint = 0; for (const [a, b, much] of waves) light += much * a(x, y), tint += much / 3 * b(x, y); return [base[0] + light + tint, base[1] + light, base[2] + light - tint]; }, () => 1);
    // Things with a light and a dark side, often with a strong color
    for (let n = some(6); n; n--) {
        const color = often(50) ? one(strong) : [some(256), some(256), some(256)], r = between(3, Math.max(4, Math.min(w, h) >> 1)), [x0, y0] = [some(w), some(h)], shade = cloud(random, 5);
        const paint = (x, y) => color.map(c => c * (0.75 + 0.35 * (x0 - x + y0 - y) / (2 * r)) + 12 * fine * shade(x, y));
        s.paint(paint, ...often(60) ? disc(x0, y0, r) : line(x0, y0, some(w), some(h), between(1, 9)));
    }
    if (grain) for (const p of s.all) for (let k = 0; k < 3; k++) p[k] += some(2 * grain + 1) - grain;
    return s.finish();
}

/** Rows of marks like letters. soft: their edges are gray, or colored as on some screens. */
function letters({ some, one, often }, s, [x0, y0, x1, y1], ink, size) {
    const soft = one(["no", "gray", "gray", "color"]), wide = Math.max(3, Math.round(size * 0.6));
    for (let y = y0; y + size < y1; y += Math.round(size * 1.6)) for (let x = x0, end = x0 + (x1 - x0) * (40 + some(61)) / 100; x + wide < end; x += wide + (often(18) ? wide : 0)) {
        const slope = soft === "no" ? 0 : some(100) / 100, parts = [some(3) && [x, y, x, y + size - 1], some(3) && [x, y + (size >> 1), x + wide - 2, y + (size >> 1)], some(2) && [x + wide - 2, y, x + wide - 2 - slope, y + size - 1], some(2) && [x, y, x + wide - 2, y + slope]].filter(Boolean);
        for (const [a, b, c, d] of parts) {
            if (soft === "color") for (const k of [0, 1, 2]) s.paint((x, y) => { const p = s.all[y * s.w + x]; return p.slice(0, 3).map((v, i) => i === k ? ink[i] : v); }, ...line(a + 0.5 + (k - 1) / 3, b + 0.5, c + 0.5 + (k - 1) / 3, d + 0.5, 1));
            else if (soft === "gray") s.paint(ink, ...line(a + 0.5 + slope / 2, b + 0.5, c + 0.5 + slope / 2, d + 0.5, 1));
            else s.paint(ink, ...box(Math.min(a, c), Math.min(b, d), Math.max(a, c) + 1, Math.max(b, d) + 1));
        }
    }
}

function screen(random, w, h) {
    const { one, some, often, between } = random, dark = often(35), [ground, ink, panel] = dark ? [[24, 26, 32], [225, 228, 232], [40, 44, 52]] : [one([[255, 255, 255], [246, 248, 250]]), one([[0, 0, 0], [36, 41, 47], [90, 90, 90]]), one([[255, 255, 255], [234, 238, 242]])], s = sheet(w, h, ground);
    for (let n = 1 + some(4); n; n--) {
        const x0 = some(w), y0 = some(h), x1 = Math.min(w, x0 + between(10, w)), y1 = Math.min(h, y0 + between(8, h)), edge = often(60) ? one(strong) : [160, 160, 160], kind = some(10);
        s.paint(kind < 6 ? panel : often(50) ? one(strong) : panel, ...box(x0, y0, x1, y1));
        if (often(70)) for (const side of [[x0, y0, x1, y0 + 1], [x0, y1 - 1, x1, y1], [x0, y0, x0 + 1, y1], [x1 - 1, y0, x1, y1]]) s.paint(edge, ...box(...side));
        if (kind < 7) letters(random, s, [x0 + 3, y0 + 3, x1 - 2, y1 - 2], often(75) ? ink : one(strong), between(5, 11));
        else if (x1 - x0 > 8 && y1 - y0 > 8) { const inside = photo(random, x1 - x0, y1 - y0); s.paint((x, y) => { const p = inside.pixels[(y - y0) * inside.w + x - x0]; return [p & 255, p >>> 8 & 255, p >>> 16 & 255]; }, ...box(x0 + 1, y0 + 1, x1 - 1, y1 - 1)); }
    }
    for (let n = some(4); n; n--) s.paint(one(strong), ...disc(some(w), some(h), between(2, 7)));
    return s.finish();
}

function chart(random, w, h) {
    const { one, some, often, between } = random, dark = often(25), s = sheet(w, h, dark ? [20, 20, 28] : [255, 255, 255]), gray = dark ? [70, 70, 80] : [220, 220, 220], step = between(8, 30), wide = one([1, 1, 1.5, 2, 3]);
    for (let y = step; y < h; y += step) s.paint(gray, ...box(0, y, w, y + 1));
    if (often(50)) for (let x = step; x < w; x += step) s.paint(gray, ...box(x, 0, x + 1, h));
    if (often(40)) for (let x = 3; x < w; x += 9) { const tall = some(h), color = one(strong); s.paint(color, ...box(x, h - tall, x + 6, h)); }
    for (let n = 1 + some(4); n; n--) {
        const color = one(strong), each = between(4, 14);
        for (let x = 0, y = some(h), next; x < w; x += each, y = next) next = Math.min(h - 1, Math.max(0, y + some(21) - 10)), s.paint(color, ...line(x, y, x + each, next, wide));
    }
    letters(random, s, [2, 2, w >> 1, 14], dark ? [230, 230, 230] : [40, 40, 40], 6);
    return s.finish();
}

/** A stamp or logo in front of nothing, with soft edges and sometimes a shadow */
function stamp(random, w, h) {
    const { one, some, often, between } = random, s = sheet(w, h, [some(256), some(256), some(256)].map(v => often(50) ? 0 : v), 0), [x0, y0, r] = [w / 2, h / 2, Math.min(w, h) * (30 + some(20)) / 100];
    if (often(40)) s.paint([0, 0, 0], (x, y) => 0.4 * Math.max(0, 1 - Math.hypot(x - x0 - 2, y - y0 - 3) / (1.3 * r)));
    const from = one(strong), to = one(strong), slope = often(50);
    s.paint(slope ? (x, y) => from.map((v, k) => mix(v, to[k], Math.min(1, Math.max(0, (x + y) / (w + h))))) : from, ...often(60) ? disc(x0, y0, r) : box(x0 - r, y0 - r, x0 + r, y0 + r));
    for (let n = some(4); n; n--) s.paint(often(50) ? [255, 255, 255] : one(strong), ...often(50) ? disc(some(w), some(h), between(1, 8)) : line(some(w), some(h), some(w), some(h), between(1, 4)));
    if (often(20)) { const whole = between(40, 250); for (const p of s.all) p[3] = p[3] * whole / 255; }
    return s.finish();
}

function gradient(random, w, h) {
    const { some, often } = random, [a, b, c] = Array.from({ length: 3 }, () => [some(256), some(256), some(256)]), noise = often(50) ? some(3) : 0, near = often(50) ? a.map((v, k) => v + (b[k] - v) / 8) : b, s = sheet(w, h);
    s.paint((x, y) => a.map((v, k) => mix(mix(v, near[k], x / w), c[k], often(0) || y / h / 2) + (noise ? some(2 * noise + 1) - noise : 0)), () => 1);
    return s.finish();
}

export const scenes = { photo, screen, chart, stamp, gradient };
