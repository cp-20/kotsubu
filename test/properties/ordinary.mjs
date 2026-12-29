// Pictures like the ones that people convert: photos, screens, pages of text, charts, gradients, icons, scans and recordings, in ordinary sizes. pictures.mjs
// aims at the borders of the code instead, and most of its pictures are small and strange.
// A picture comes from { kind, w, h, seed, knobs }, and knobs are eight numbers from 0 to 1 with a meaning for each kind. So a search can change a slow or
// large example a little and look whether it gets worse, and a line of text is enough to repeat it.

/** Random numbers from 0 to 1, always the same for a seed */
export function numbers(seed) {
    let a = seed >>> 0;
    return () => { a = a + 0x6d2b79f5 | 0; let t = Math.imul(a ^ a >>> 15, 1 | a); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; };
}

const clamp = v => v < 0 ? 0 : v > 255 ? 255 : v | 0, mix = (from, to, part) => from + (to - from) * part;
const hue = (h, s, l) => [0, 8, 4].map(n => { const k = (n + h * 12) % 12; return 255 * (l - s * Math.min(l, 1 - l) * Math.max(-1, Math.min(k - 3, 9 - k, 1))); });

/** A canvas with numbers for red, green, blue and alpha, all from 0 to 255 */
function canvas(w, h, ground) {
    const data = new Float32Array(4 * w * h);
    if (ground) for (let i = 0; i < data.length; i += 4) data[i] = ground[0], data[i + 1] = ground[1], data[i + 2] = ground[2], data[i + 3] = 255;
    // Put a color on a pixel that covers so much of it.
    const put = (x, y, [r, g, b], part) => {
        if (part <= 0) return;
        const i = 4 * (y * w + x), under = data[i + 3] / 255, all = part + under * (1 - part), k = part / all;
        data[i] = mix(data[i], r, k), data[i + 1] = mix(data[i + 1], g, k), data[i + 2] = mix(data[i + 2], b, k), data[i + 3] = 255 * all;
    };
    /** A shape: `far` says how far a place is outside of it, in pixels. Edges are soft, unless `hard` is set. `color` can depend on the place. */
    const shape = (x0, y0, x1, y1, far, color, { hard, part = 1, soft = 1 } = {}) => {
        const own = typeof color === "function";
        for (let y = Math.max(0, Math.floor(y0)); y < Math.min(h, Math.ceil(y1)); y++) for (let x = Math.max(0, Math.floor(x0)); x < Math.min(w, Math.ceil(x1)); x++) {
            const d = far(x + 0.5, y + 0.5), cover = hard ? +(d < 0) : 0.5 - d / soft;
            if (cover > 0) put(x, y, own ? color(x, y) : color, part * Math.min(1, cover));
        }
    };
    return {
        w, h, data, put, shape,
        box: (x, y, bw, bh, color, { round = 0, ...how } = {}) => shape(x, y, x + bw, y + bh, (px, py) => {
            const a = Math.abs(px - x - bw / 2) - bw / 2 + round, b = Math.abs(py - y - bh / 2) - bh / 2 + round;
            return Math.hypot(Math.max(a, 0), Math.max(b, 0)) + Math.min(Math.max(a, b), 0) - round;
        }, color, how),
        disc: (x, y, r, color, { ring = 0, ...how } = {}) => shape(x - r - 2, y - r - 2, x + r + 2, y + r + 2, (px, py) => { const d = Math.hypot(px - x, py - y) - r; return ring ? Math.abs(d) - ring / 2 : d; }, color, how),
        line: (ax, ay, bx, by, wide, color, how) => {
            const dx = bx - ax, dy = by - ay, n = dx * dx + dy * dy || 1, m = wide / 2 + 1;
            shape(Math.min(ax, bx) - m, Math.min(ay, by) - m, Math.max(ax, bx) + m, Math.max(ay, by) + m, (px, py) => { const t = Math.max(0, Math.min(1, ((px - ax) * dx + (py - ay) * dy) / n)); return Math.hypot(px - ax - t * dx, py - ay - t * dy) - wide / 2; }, color, how);
        },
    };
}

/** Letters of a made-up alphabet: 2 to 4 strokes between places of a grid, as large as a font of this size has them */
function font(size, { bold, hard } = {}) {
    const next = numbers(4711), wide = Math.max(3, Math.round(size * 0.55)), high = Math.max(5, Math.round(size)), thick = Math.max(0.9, size * (bold ? 0.16 : 0.09));
    const letters = Array.from({ length: 36 }, () => {
        const c = canvas(wide, high), at = () => [wide * (0.18 + 0.32 * Math.floor(3 * next())), high * (0.2 + 0.2 * Math.floor(4 * next()))];
        let last = at();
        for (let n = 2 + Math.floor(3 * next()); n; n--) { const to = at(); c.line(...last, ...to, thick, [0, 0, 0], { hard }), last = to; }
        return Float32Array.from({ length: wide * high }, (_, i) => c.data[4 * i + 3] / 255);
    });
    return { wide, high, letters };
}
function write(c, f, x, y, count, color, next) {
    for (let k = 0, left = 0; k < count; k++, left--, x += f.wide) {
        if (left <= 0) { left = 2 + Math.floor(9 * next()); continue; }
        const letter = f.letters[Math.floor(36 * next() * next())];
        for (let j = 0; j < f.high; j++) for (let i = 0; i < f.wide; i++) if (letter[j * f.wide + i] && x + i >= 0 && x + i < c.w && y + j >= 0 && y + j < c.h) c.put(x + i, y + j, typeof color === "function" ? color(x + i, y + j) : color, letter[j * f.wide + i]);
    }
}

/** Something like a photo in a part of a canvas: noise of all sizes, where small waves are weaker, some things with edges, and the noise of a camera */
function photo(c, [x0, y0, w, h], next, [rough, grain, strong, things, colorful]) {
    const light = new Float32Array(w * h).fill(128), tints = [light.slice(), light.slice()], most = Math.max(w, h);
    // The smallest waves are the slowest to draw, and all sizes go down to 2 pixels.
    for (let size = most, power = 30 + 60 * strong; size >= 2; size /= 2, power *= mix(0.35, 0.85, rough)) for (const [plane, part] of [[light, 1], [tints[0], colorful], [tints[1], colorful]]) {
        if (power * part < 0.4 || plane !== light && size < 6) continue;
        const across = Math.ceil(w / size) + 2, table = Float32Array.from({ length: across * (Math.ceil(h / size) + 2) }, () => (next() - 0.5) * 2 * power * part);
        const smooth = n => Array.from({ length: n }, (_, i) => { const t = i / size, k = Math.floor(t), f = t - k; return [k, f * f * (3 - 2 * f)]; }), xs = smooth(w), left = Int32Array.from(xs, v => v[0]), how = Float32Array.from(xs, v => v[1]);
        smooth(h).forEach(([row, g], y) => {
            for (let x = 0, i = y * w; x < w; x++, i++) {
                const a = row * across + left[x], f = how[x], up = table[a] + (table[a + 1] - table[a]) * f, down = table[a + across] + (table[a + across + 1] - table[a + across]) * f;
                plane[i] += up + (down - up) * g;
            }
        });
    }
    const all = [];
    for (let n = Math.floor(things * 12); n > 0; n--) all.push({ x: next() * w, y: next() * h, a: (0.03 + 0.3 * next()) * most, b: (0.03 + 0.3 * next()) * most, by: (next() - 0.5) * 160, u: (next() - 0.5) * 150 * colorful, v: (next() - 0.5) * 150 * colorful, soft: 0.02 + 0.1 * next() ** 3, box: next() < 0.4 });
    for (const { x, y, a, b, by, u, v, soft, box } of all) for (let py = Math.max(0, Math.floor(y - 1.2 * b)); py < Math.min(h, y + 1.2 * b); py++) for (let px = Math.max(0, Math.floor(x - 1.2 * a)); px < Math.min(w, x + 1.2 * a); px++) {
        const dx = (px - x) / a, dy = (py - y) / b, d = box ? Math.max(Math.abs(dx), Math.abs(dy)) : Math.sqrt(dx * dx + dy * dy), part = Math.min(1, Math.max(0, (1 - d) / soft)), i = py * w + px;
        if (part) light[i] += part * by * (1 - 0.4 * dy), tints[0][i] += part * u, tints[1][i] += part * v;
    }
    const noise = 24 * grain ** 2;
    for (let y = 0, i = 0; y < h; y++) for (let x = 0; x < w; x++, i++) {
        if (x + x0 >= c.w || y + y0 >= c.h || x + x0 < 0 || y + y0 < 0) continue;
        const n = noise ? (next() + next() + next() - 1.5) * noise : 0, l = light[i] + n, u = tints[0][i] - 128, v = tints[1][i] - 128, o = noise ? (next() - 0.5) * noise : 0, at = 4 * ((y + y0) * c.w + x + x0);
        c.data[at] = l + 1.4 * v + o, c.data[at + 1] = l - 0.34 * u - 0.71 * v, c.data[at + 2] = l + 1.77 * u - o, c.data[at + 3] = 255;
    }
}

const themes = next => next() < 0.65 ? { ground: [255, 255, 255], panel: [245, 246, 248], ink: [36, 41, 47], faint: [120, 128, 138], edge: [208, 215, 222] } : { ground: [30, 30, 30], panel: [37, 37, 38], ink: [212, 212, 212], faint: [128, 128, 128], edge: [60, 60, 60] };

/** A window with a bar, a list on its side, lines of text, buttons, small pictures and perhaps a photo */
function screen(c, next, [size, dense, colorful, photos, hard]) {
    const { w, h } = c, t = themes(next), point = Math.max(5, Math.round(mix(8, 26, size))), f = font(point, { hard: hard > 0.7 }), title = font(Math.round(point * 1.5), { bold: true, hard: hard > 0.7 }), row = Math.round(point * mix(2.2, 1.3, dense));
    const colors = Array.from({ length: 6 }, () => hue(next(), 0.4 + 0.6 * colorful, 0.35 + 0.3 * next())), accent = () => colors[Math.floor(next() * colors.length)], side = Math.round(w * (0.12 + 0.15 * next())), bar = Math.round(point * 2.6);
    c.box(0, 0, w, h, t.ground, { hard: true }), c.box(0, 0, w, bar, next() < 0.4 ? accent() : t.panel, { hard: true }), c.box(0, bar, side, h, t.panel, { hard: true }), c.box(side, bar, 1, h, t.edge, { hard: true });
    write(c, title, Math.round(point), Math.round(point * 0.5), 18, t.ink, next);
    for (let y = bar + row; y < h - row; y += row) if (next() < 0.8) { if (next() < 0.3) c.disc(point, y + point / 2, point * 0.4, accent()); write(c, f, Math.round(point * 1.8), y, Math.max(1, Math.floor((side - 2.5 * point) / f.wide * (0.3 + 0.7 * next()))), next() < 0.2 ? accent() : t.faint, next); }
    for (let y = bar + row, x0 = side + point; y < h - row;) {
        const kind = next();
        if (kind < 0.08) write(c, title, x0, y, 10 + Math.floor(20 * next()), t.ink, next), y += Math.round(row * 1.8);
        else if (kind < 0.14) { for (let x = x0, n = 1 + Math.floor(5 * next()); n && x < w - 8 * point; n--) { const wide = Math.round(point * (4 + 6 * next())), color = accent(); c.box(x, y, wide, Math.round(point * 1.9), color, { round: point * 0.4 }), write(c, f, x + Math.round(point * 0.7), y + Math.round(point * 0.45), Math.floor((wide - point) / f.wide), [255, 255, 255], next), x += wide + point; } y += Math.round(row * 1.9); }
        else if (kind < 0.14 + 0.2 * photos) { const wide = Math.round(Math.min(w - x0 - point, w * (0.2 + 0.5 * next()))), high = Math.round(Math.min(h - y - point, wide * 0.6)); if (wide > 8 && high > 8) photo(c, [x0, y, wide, high], next, [0.3 + 0.4 * next(), 0.3 * next(), next(), next(), next()]); y += high + row; }
        else if (kind < 0.42) { c.box(x0, y - 3, w - x0 - point, 1, t.edge, { hard: true }), y += Math.round(row * 0.5); }
        else {
            // Lines of code or text, some words in other colors
            for (let x = x0 + (next() < 0.4 ? 2 * f.wide * Math.floor(4 * next()) : 0); x < w - 10 * f.wide;) { const n = 3 + Math.floor(16 * next()); write(c, f, x, y, n, next() < 0.35 * colorful + 0.05 ? accent() : t.ink, next), x += n * f.wide; if (next() < 0.12) break; }
            y += row;
        }
    }
}

const kinds = {
    /** rough, grain, strong, things, colorful */
    photo(c, next, knobs) { photo(c, [0, 0, c.w, c.h], next, knobs); },
    screen,
    /** Size of the letters, distance of the lines, letters of other colors, hard edges */
    text(c, next, [size, dense, colorful, hard, ground]) {
        const t = themes(next), point = Math.max(5, Math.round(mix(7, 40, size ** 2))), f = font(point, { hard: hard > 0.75, bold: next() < 0.2 }), row = Math.round(point * mix(2, 1.15, dense));
        c.box(0, 0, c.w, c.h, ground > 0.7 ? hue(next(), 0.5, 0.9) : t.ground, { hard: true });
        for (let y = row >> 1; y < c.h; y += row) if (next() < 0.92) write(c, f, point, y, Math.max(1, Math.floor((c.w - 2 * point) / f.wide * (next() < 0.8 ? 1 : next()))), next() < 0.4 * colorful ? hue(next(), 0.8, 0.45) : t.ink, next);
    },
    /** Lines, bars, areas and circles on a grid. Number of things, width of lines, number of colors, hard edges, transparent areas, gradients in shapes */
    chart(c, next, [many, wide, colors, hard, clear, slopes, bare]) {
        const { w, h } = c, side = Math.min(w, h), all = Array.from({ length: 1 + Math.floor(12 * colors) }, () => hue(next(), 0.6 + 0.4 * next(), 0.35 + 0.3 * next())), how = { hard: hard > 0.75 }, one = () => {
            const color = all[Math.floor(next() * all.length)];
            if (next() > slopes) return color;
            const to = all[Math.floor(next() * all.length)];
            return (x, y) => color.map((v, i) => mix(v, to[i], (x + y) / (w + h)));
        }, part = () => next() < clear ? 0.2 + 0.6 * next() : 1;
        if (bare < 0.8) c.box(0, 0, w, h, next() < 0.8 ? [255, 255, 255] : hue(next(), 0.4, 0.15), { hard: true });
        for (let k = 1; k < 8 && next() < 0.9; k++) c.line(0, h * k / 8, w, h * k / 8, Math.max(1, side / 500), [190, 190, 190], how);
        for (let n = 1 + Math.floor(40 * many ** 2); n; n--) {
            const kind = next(), x = next() * w, y = next() * h, size = side * (0.02 + 0.3 * next() ** 2);
            if (kind < 0.3) { const step = w / (4 + Math.floor(40 * next())), color = one(), line = mix(1, 8, wide) * side / 400 + 0.7; for (let px = 0, py = y; px < w; px += step) { const to = Math.max(0, Math.min(h, py + (next() - 0.5) * size * 2)); c.line(px, py, px + step, to, line, color, how), py = to; } }
            else if (kind < 0.55) c.box(x, y, size * 0.6, h - y, one(), { ...how, part: part() });
            else if (kind < 0.75) c.disc(x, y, size, one(), { ...how, part: part(), ring: next() < 0.3 ? size * 0.2 : 0 });
            else if (kind < 0.9) c.box(x, y, size * 2, size, one(), { ...how, part: part(), round: size * 0.2 });
            else write(c, font(Math.max(6, Math.round(size * 0.4)), how), Math.round(x), Math.round(y), 12, [60, 60, 60], next);
        }
    },
    /** Slopes between a few colors, perhaps with a grid of dots like GIF files have or with noise, and with some shapes */
    gradient(c, next, [stops, turn, grain, shapes, radial, steps]) {
        const { w, h } = c, all = Array.from({ length: 2 + Math.floor(4 * stops) }, () => hue(next(), 0.3 + 0.7 * next(), 0.2 + 0.6 * next())), a = Math.cos(turn * 7), b = Math.sin(turn * 7), far = Math.abs(a) * w + Math.abs(b) * h, [x0, y0] = [next() * w, next() * h], noise = grain > 0.5 ? 12 * (grain - 0.5) : 0, bands = steps > 0.7 ? 4 + Math.floor(60 * next()) : 0;
        for (let y = 0, i = 0; y < h; y++) for (let x = 0; x < w; x++, i += 4) {
            let t = radial > 0.6 ? Math.hypot(x - x0, y - y0) / (w + h) * 1.4 : ((a < 0 ? x - w : x) * a + (b < 0 ? y - h : y) * b) / far;
            t = Math.min(0.9999, Math.max(0, t)), t = bands ? Math.floor(t * bands) / bands : t;
            const k = Math.floor(t * (all.length - 1)), f = t * (all.length - 1) - k, n = noise ? (next() - 0.5) * noise : 0;
            for (let v = 0; v < 3; v++) c.data[i + v] = mix(all[k][v], all[k + 1][v], f) + n;
            c.data[i + 3] = 255;
        }
        for (let n = Math.floor(6 * shapes); n; n--) c.disc(next() * w, next() * h, Math.min(w, h) * 0.3 * next(), [255, 255, 255], { part: next() });
        if (shapes > 0.6) write(c, font(Math.max(8, Math.round(h / 12)), { bold: true }), Math.round(w * 0.1), Math.round(h * 0.4), 16, [255, 255, 255], next);
    },
    /** A few soft shapes on nothing: a logo, a stamp or an emoji. Number of shapes, colors, width of lines, gradients, shadow, hard edges, ground */
    icon(c, next, [many, colors, wide, slopes, shadow, hard, ground]) {
        const { w, h } = c, side = Math.min(w, h), all = Array.from({ length: 1 + Math.floor(5 * colors) }, () => next() < 0.15 ? [20, 20, 20] : hue(next(), 0.5 + 0.5 * next(), 0.3 + 0.4 * next())), how = { hard: hard > 0.8 };
        const one = () => { const color = all[Math.floor(next() * all.length)], to = color.map(v => Math.min(255, v * 1.5 + 30)); return next() < slopes ? (x, y) => color.map((v, i) => mix(v, to[i], y / h)) : color; };
        if (ground > 0.75) c.box(0, 0, w, h, one(), { round: next() < 0.5 ? side * 0.2 : 0 });
        if (shadow > 0.5) c.disc(w * 0.5, h * 0.55, side * 0.4, [0, 0, 0], { part: 0.4, soft: side * 0.2 });
        for (let n = 1 + Math.floor(8 * many); n; n--) {
            const x = w * (0.2 + 0.6 * next()), y = h * (0.2 + 0.6 * next()), size = side * (0.08 + 0.3 * next()), kind = next();
            if (kind < 0.35) c.disc(x, y, size, one(), { ...how, ring: next() < 0.4 ? side * mix(0.02, 0.12, wide) : 0 });
            else if (kind < 0.6) c.box(x - size, y - size, size * 1.6, size * 1.6, one(), { ...how, round: size * 0.5 * next() });
            else c.line(x, y, w * (0.15 + 0.7 * next()), h * (0.15 + 0.7 * next()), side * mix(0.02, 0.14, wide), one(), how);
        }
        if (next() < 0.3) write(c, font(Math.max(6, Math.round(side * 0.3)), { bold: true }), Math.round(w * 0.1), Math.round(h * 0.35), 7, one(), next);
    },
    /** Large squares, as in old games. Their size, number of colors, share of other squares than the one before, transparent ones */
    pixels(c, next, [size, colors, turn, clear]) {
        const side = 1 + Math.floor(12 * size), all = Array.from({ length: 2 + Math.floor(30 * colors) }, () => hue(next(), 0.7, 0.2 + 0.6 * next())), across = Math.ceil(c.w / side), table = [];
        for (let i = 0; i < across * Math.ceil(c.h / side); i++) { const r = next(); table.push(r > turn && i ? table[i - 1] : r < turn * 0.4 && i >= across ? table[i - across] : next() < clear * 0.5 ? null : all[Math.floor(next() * all.length)]); }
        for (let y = 0; y < c.h; y++) for (let x = 0; x < c.w; x++) { const color = table[Math.floor(y / side) * across + Math.floor(x / side)]; if (color) c.put(x, y, color, 1); }
    },
    /** A page of text on paper, as a scanner sees it: uneven light, soft letters and noise */
    scan(c, next, [size, dense, grain, dark, tint]) {
        photo(c, [0, 0, c.w, c.h], next, [0.1, grain, 0, 0, 0]);
        const paper = hue(0.12, 0.4 * tint, mix(0.95, 0.75, dark));
        for (let i = 0; i < c.data.length; i += 4) { const n = c.data[i] - 128; for (let v = 0; v < 3; v++) c.data[i + v] = paper[v] + n * 0.4; }
        const f = font(Math.max(6, Math.round(mix(8, 30, size)))), row = Math.round(f.high * mix(2, 1.2, dense));
        for (let y = row; y < c.h - row; y += row) if (next() < 0.9) write(c, f, 2 * f.high, y, Math.max(1, Math.floor((c.w - 4 * f.high) / f.wide * (next() < 0.8 ? 1 : next()))), [50, 48, 55], next);
        const noise = 30 * grain ** 2;
        for (let i = 0; i < c.data.length; i += 4) { const n = (next() + next() - 1) * noise; for (let v = 0; v < 3; v++) c.data[i + v] += n; }
    },
    /** Parts of other kinds next to each other: a page of a magazine or a collage */
    collage(c, next, knobs) {
        screen(c, next, knobs);
        for (let n = 1 + Math.floor(4 * knobs[5]); n; n--) { const w = Math.floor(c.w * (0.15 + 0.4 * next())), h = Math.floor(c.h * (0.15 + 0.4 * next())); if (w > 8 && h > 8) photo(c, [Math.floor(next() * (c.w - w)), Math.floor(next() * (c.h - h)), w, h], next, [knobs[6], knobs[7] * 0.5, next(), next(), next()]); }
    },
};
export const stills = Object.keys(kinds);

function words(data) {
    const pixels = new Uint32Array(data.length / 4);
    for (let i = 0, j = 0; j < pixels.length; i += 4, j++) { const a = clamp(data[i + 3] + 0.5); pixels[j] = a ? (clamp(data[i] + 0.5) | clamp(data[i + 1] + 0.5) << 8 | clamp(data[i + 2] + 0.5) << 16 | a << 24) >>> 0 : 0; }
    return pixels;
}

/** { w, h, pixels } with red in the lowest byte of each pixel and alpha in the highest one */
export function draw({ kind, w, h, seed, knobs }) {
    const c = canvas(w, h);
    kinds[kind](c, numbers(seed), knobs);
    return { w, h, pixels: words(c.data) };
}

/** Frames of a recording, or of a small animation: what moves, how fast, how much of the picture, and how often the scene changes */
export const moves = {
    /** Somebody types: some letters more in each frame */
    typing(c, next, k, [speed]) { const f = font(Math.max(6, Math.round(c.h / 24))); for (let n = 1 + Math.floor(4 * speed), at = k * n; n; n--, at++) { const across = Math.max(1, Math.floor(c.w * 0.6 / f.wide)); write(c, f, Math.round(c.w * 0.3) + (at % across - 1) * f.wide, Math.round(c.h * 0.4) + Math.floor(at / across) * f.high * 2, 2, [200, 60, 60], next); } },
    /** The picture moves up, and new rows come in from below */
    scroll(c, next, k, [speed]) { const by = Math.max(1, Math.round(speed * 0.1 * c.h)), row = 4 * c.w; c.data.copyWithin(0, by * row); for (let y = c.h - by; y < c.h; y++) c.data.copyWithin(y * row, (y * 7 + k) % Math.max(1, c.h - by) * row, ((y * 7 + k) % Math.max(1, c.h - by) + 1) * row); },
    /** A part of the screen plays a film */
    film(c, next, k, [speed, part], seed) { const w = Math.min(c.w, Math.max(8, Math.floor(c.w * mix(0.2, 1, part)))), h = Math.min(c.h, Math.max(8, Math.floor(c.h * mix(0.2, 1, part)))); photo(c, [c.w - w >> 1, c.h - h >> 1, w, h], numbers(next() < 0.05 ? seed + k : seed), [0.4, 0.2, 0.6, speed, 0.7]); const by = Math.floor(k * speed * 8); if (by) for (let y = 0; y < h; y++) { const at = 4 * (((c.h - h >> 1) + y) * c.w + (c.w - w >> 1)), row = c.data.slice(at, at + 4 * w), n = 4 * (by % w); c.data.set(row.subarray(n), at), c.data.set(row.subarray(0, n), at + 4 * w - n); } },
    /** Shapes move over it. What they leave is drawn again from the first picture. */
    things(c, next, k, [speed, part], seed, first) { c.data.set(first); const own = numbers(seed); for (let n = 1 + Math.floor(5 * part); n; n--) { const [x, y, a, b, r] = [own(), own(), own() - 0.5, own() - 0.5, own()], at = (p, by, all) => ((p * all + by * k * speed * 20) % all + all) % all; c.disc(at(x, a, c.w), at(y, b, c.h), Math.min(c.w, c.h) * (0.05 + 0.2 * r), hue(own(), 0.8, 0.5)); } },
};

/** A movie { w, h, frames, plays } whose first frame is a picture of one of these kinds. `move` says what happens after it. */
export function record({ move, count, ...first }) {
    const { kind, w, h, seed, knobs } = first, c = canvas(w, h), next = numbers(seed);
    kinds[kind](c, next, knobs);
    const start = c.data.slice(), frames = [];
    for (let k = 0; k < count; k++) {
        if (k) moves[move](c, next, k, knobs.slice(5), seed, start);
        frames.push({ x: 0, y: 0, w, h, pixels: words(c.data), time: 100, gone: 0, blend: false });
    }
    return { w, h, frames, plays: 0 };
}

/** The numbers of an ordinary picture with at most `most` pixels. Sides are mostly between 200 and 1600 pixels, and those of icons 16 to 512. */
export function ordinary({ some, one, often, between }, { most = 4e6, moving, kind = one(["photo", "photo", "photo", "screen", "screen", "screen", "text", "chart", "chart", "gradient", "icon", "icon", "pixels", "scan", "collage"]) } = {}) {
    const knobs = Array.from({ length: 8 }, () => some(101) / 100), seed = some(2 ** 30), usual = [16, 32, 48, 64, 96, 128, 200, 256, 320, 400, 480, 512, 640, 800, 1000, 1024, 1200, 1280, 1600, 1920, 2048, 3000, 4000];
    const small = kind === "icon" || kind === "pixels" && often(60), side = () => { const from = small ? 0 : 6, to = small ? 12 : usual.length; return often(70) ? usual[from + Math.floor((to - from) * (some(1000) / 1000) ** 1.4)] : between(small ? 1 : 100, small ? 400 : 1700); };
    for (;;) {
        const w = side(), h = often(small ? 70 : 10) ? w : often(75) ? Math.max(1, Math.round(w * one([0.5, 0.5625, 0.667, 0.75, 1.333, 1.5, 2]))) : side();
        if (w * h > most) continue;
        return { kind, w, h, seed, knobs, ...moving && { move: one(Object.keys(moves)), count: between(2, 30) } };
    }
}

/** The same numbers, but for one or two of them. A search goes on from the worst example like this. */
export function changed(random, example, most = 4e6) {
    const { some, one, often } = random, next = { ...example, knobs: example.knobs.slice() };
    for (let n = often(40) ? 2 : 1; n; n--) {
        const what = some(100);
        if (what < 55) { const i = some(8); next.knobs[i] = often(25) ? some(101) / 100 : Math.max(0, Math.min(1, next.knobs[i] + (some(41) - 20) / 100)); }
        else if (what < 70) next.seed = some(2 ** 30);
        else if (what < 90) { const side = one(["w", "h"]); next[side] = Math.max(1, often(30) ? next[side] + one([-1, 1]) : Math.round(next[side] * (0.7 + some(60) / 100))); }
        else if (next.move) next.count = Math.max(2, next.count + some(9) - 4);
        else next.kind = often(30) ? one(stills) : next.kind;
    }
    return next.w * next.h > most ? example : next;
}
