// Pictures that aim at the places where code can go wrong: a single pixel that is different, numbers of colors around the limits of tables, sides around those
// of vectors and tiles, and parts of a picture that have nothing in common. Noise finds little of that, because everything occurs everywhere in it.
// A picture is { w, h, pixels }, and pixels are words with red in the lowest byte and alpha in the highest one. All numbers come from `chance` in sources.mjs.

const around = (...sizes) => sizes.flatMap(n => [n - 1, n, n + 1]);
/** Numbers of colors at the limits of palettes, tables and caches */
export const counts = [1, 2, 3, 4, 5, 15, 16, 17, 18, 64, 128, 254, 255, 256, 257, 300, 1000, 2500];
const extreme = [[1, 2048], [2048, 1], [8192, 3], [3, 8192], [513, 2], [2, 513], [1025, 5], [4097, 2]];

/** The sides of a picture with at most `most` pixels */
export function sizeFor({ some, one, between, often }, most = 6000) {
    // Some limits are only there for large pictures, like 2^18 pixels.
    if (most > 1e5) return [between(200, 700), between(200, 700)];
    const long = extreme.filter(([w, h]) => w * h <= 4 * most);
    if (long.length && often(1.5)) return one(long);
    const side = () => {
        const kind = some(100);
        return kind < 22 ? between(1, 5) : kind < 52 ? one(around(8, 16)) : kind < 67 ? one(around(24, 32, 48)) : kind < 77 ? one(around(64, 128)) : kind < 80 ? one(around(256, 512)) : between(6, 90);
    };
    for (;;) {
        const w = side(), h = side();
        if (w * h <= most) return [w, h];
    }
}

/** A place that code can treat on its own: a corner, where a row begins or ends, the sides of vectors, tiles and macroblocks, or anywhere */
export function placeIn({ some, one }, w, h) {
    const on = (n, edges) => { const all = [...edges, n - 1, n - 2, n >> 1].filter(v => v >= 0 && v < n); return some(6) ? one(all) : some(n); };
    return on(h, [0, 0, 0, 1, 2, 15, 16]) * w + on(w, [0, 0, 1, 2, 3, 4, 7, 8, 15, 16, 31, 32]);
}

const byte = v => v & 255, clamp = v => v < 0 ? 0 : v > 255 ? 255 : v | 0;
const word = (r, g, b, a = 255) => (r | g << 8 | b << 16 | a << 24) >>> 0;

/** Functions that fill a picture: each gets the numbers and the size, and gives the color of the pixel (x, y). They are called row by row. */
const kinds = {
    flat({ some }) { const c = some(2 ** 24); return () => c; },
    // Any colors of a table. Some occur much more often than others, or all about as often.
    table({ some, one, often }, w, h) {
        const colors = tableOf({ some, often }, one(counts)), skewed = often(40);
        return () => colors[skewed ? Math.floor(colors.length * (some(1000) / 1000) ** 4) : some(colors.length)];
    },
    // Each color of the table in its turn, so that all of them are there, and the numbers of colors are exact
    turns({ some, one, often }) { const colors = tableOf({ some, often }, one(counts)), step = one([1, 1, 7]); let i = 0; return () => colors[(i += step) % colors.length]; },
    runs({ some, one, often }) {
        const colors = tableOf({ some, often }, one(counts)), most = one([3, 9, 40, 300, 5000]);
        let left = 0, c;
        return () => { if (left-- <= 0) c = colors[some(colors.length)], left = some(most); return c; };
    },
    gradient({ some, one }) {
        const from = [some(256), some(256), some(256)], across = from.map(() => one([0, 0, 1, 2, 3, -1, some(9)])), down = from.map(() => one([0, 0, 1, 1, 2, -2, some(9)])), noise = one([0, 0, 0, 1, 3]);
        return (x, y) => word(...from.map((v, i) => byte(v + across[i] * x + down[i] * y + (noise && some(noise + 1)))));
    },
    // Slow waves with some noise, like a photo
    photo({ some, one }) {
        const waves = [0, 1, 2].map(() => [some(100) / 400, some(100) / 400, some(7)]), noise = one([1, 4, 12, 40]), light = 60 + some(120);
        return (x, y) => { const all = 50 * Math.sin((x + 2 * y) / 13); return word(...waves.map(([a, b, c]) => clamp(light + all + 30 * Math.sin(a * x + b * y + c) + some(noise)))); };
    },
    // Like a photo without waves: each pixel is close to the one on its left and the one above. Some areas are calm.
    walk({ some, one }, w) {
        const step = one([2, 4, 8, 20]), calm = one([0, 0, 1, 2]), still = one([0, 0, 4, 8]), above = Array.from({ length: w }, () => [128, 128, 128]);
        let left;
        return (x, y) => {
            const from = x ? left.map((v, i) => v + above[x][i] >> 1) : above[0];
            left = above[x] = still && y % still === 0 && x || calm && (x >> 5) + (y >> 5) * 3 & calm ? from : from.map(v => clamp(v + some(2 * step + 1) - step));
            return word(...left);
        };
    },
    noise({ some, one }) { const mask = one([0xffffff, 0xffffff, 0x0f0f0f, 0xff, 0xff00, 0xff0000, 0x010101]), base = some(2 ** 24) & ~mask; return () => some(2 ** 24) & mask | base; },
    gray({ some, one }) { const levels = one([2, 4, 16, 256]), step = 255 / (levels - 1), slope = some(3); return (x, y) => (slope ? Math.floor((x * slope + y) % levels) : some(levels)) * step * 0x10101; },
    // The same small picture again and again
    tiles(random, w, h) {
        const { one, some } = random, side = one([2, 3, 5, 8, 16, 17]), tall = one([1, 2, 4, 8, 16]), tile = fill(random, side, tall, one(["table", "noise", "gradient", "runs"])), wrong = one([0, 0, 1, 5]);
        return (x, y) => wrong && some(1000) < wrong ? some(2 ** 24) : tile[y % tall * side + x % side];
    },
    // Dark marks on a light ground, with soft edges on some sides
    text({ some, one }) {
        const [ground, ink] = one([[0xffffff, 0], [0xf5f5f5, 0x333333], [0x202020, 0xe0e0e0], [some(2 ** 24), some(2 ** 24)]]), wide = 4 + some(6), high = 7 + some(8), marks = Array.from({ length: 40 }, () => some(2 ** 20)), soft = some(2);
        const mix = [0, 8, 16].reduce((all, i) => all | ((ground >> i & 255) + (ink >> i & 255) >> 1) << i, 0);
        return (x, y) => {
            const column = x % wide, row = y % high, mark = marks[(Math.floor(x / wide) * 7 + Math.floor(y / high) * 11) % 40];
            if (column > wide - 2 || row > high - 3) return ground;
            const on = c => mark >> (c >> 1) + 4 * (row >> 1) & 1;
            return on(column) ? ink : soft && column && on(column - 1) ? mix : ground;
        };
    },
    // Most pixels are those of the row above, or of one further up or to the side
    rows({ some, one, often }, w) {
        const colors = tableOf({ some, often }, one(counts)), up = one([1, 1, 2, 3]), side = one([0, 0, 1, -1, 3]), again = one([60, 90, 98]), done = [];
        return () => { const from = done.length - up * w - side, c = from >= 0 && from < done.length && some(100) < again ? done[from] : colors[some(colors.length)]; done.push(c); return c; };
    },
    // Single tiles of another kind, as with a photo in a drawing
    mixed(random, w, h) {
        const { one, some } = random, side = one([4, 8, 16, 16, 32]), all = [0, 1].map(() => one(["flat", "table", "runs", "gradient", "photo", "noise", "text", "rows"])).map(kind => fill(random, w, h, kind)), often = one([2, 2, 5, 30]);
        const across = Math.ceil(w / side), chosen = Array.from({ length: across * Math.ceil(h / side) }, () => !some(often));
        return (x, y) => all[+chosen[Math.floor(y / side) * across + Math.floor(x / side)]][y * w + x];
    },
    halves(random, w, h) {
        const { one, some } = random, all = [0, 1].map(() => one(["flat", "table", "runs", "gradient", "photo", "noise", "text", "tiles"])).map(kind => fill(random, w, h, kind)), [a, b, c] = one([[1, 0, some(w + 1)], [0, 1, some(h + 1)], [1, 1, some(w + h)]]);
        return (x, y) => all[+(a * x + b * y >= c)][y * w + x];
    },
};
function tableOf({ some, often }, n) {
    const close = often(40), first = some(2 ** 24), found = new Set();
    while (found.size < n) found.add(close ? first & 0xe0e0e0 | some(2 ** 24) & 0x1f1f1f : some(2 ** 24));
    return [...found];
}
/** The colors of such a picture */
function fill(random, w, h, kind) {
    const pixels = new Uint32Array(w * h), color = kinds[kind](random, w, h);
    for (let y = 0, i = 0; y < h; y++) for (let x = 0; x < w; x++, i++) pixels[i] = color(x, y);
    return pixels;
}

/** Make some pixels transparent: a single one, a corner, an area, a slope, or many. Colors behind alpha 0 stay, so they are hidden. */
function fade(random, w, h, pixels) {
    const { some, one, often } = random, alpha = () => one([0, 0, 0, 1, 2, 127, 128, 254, 254, some(256)]), set = (i, a) => { pixels[i] = (pixels[i] & 0xffffff | a << 24) >>> 0; };
    const [x0, y0] = [some(w), some(h)], [x1, y1] = [x0 + some(w - x0), y0 + some(h - y0)], a = alpha(), kind = some(9), slope = one([1, 2, 5]);
    if (kind < 4) for (let n = kind === 3 ? 2 : 1; n--;) set(placeIn(random, w, h), n ? alpha() : a);
    else for (let y = 0, i = 0; y < h; y++) for (let x = 0; x < w; x++, i++) {
        if (kind === 4 && x < x0 && y < y0 || kind === 5 && x >= x0 && x <= x1 && y >= y0 && y <= y1 || kind === 8 && x + y & 4) set(i, a);
        if (kind === 6) set(i, byte(x * slope + y));
        if (kind === 7) set(i, some(3) ? 255 : a === 1 ? some(256) : a);
    }
    // What is behind alpha 0 is often one color, but it can be anything.
    if (often(30)) { const c = one([0, 0xffffff, some(2 ** 24)]); for (let i = 0; i < pixels.length; i++) if (pixels[i] < 0x1000000) pixels[i] = c; }
}

/** A picture of any kind. With `simple`, alpha is 0 or 255, as in a GIF file. */
export function picture(random, { most, size = sizeFor(random, most), kind = random.one(Object.keys(kinds)), opaque, simple } = {}) {
    const { some, often } = random, [w, h] = size, pixels = fill(random, w, h, kind);
    for (let i = 0; i < pixels.length; i++) pixels[i] = (pixels[i] | 0xff000000) >>> 0;
    // A single pixel with a color of its own, or one that is only almost the same
    if (often(35)) { const at = placeIn(random, w, h); pixels[at] = (often(50) ? pixels[at] ^ 1 << some(24) : some(2 ** 24) | 0xff000000) >>> 0; }
    if (!opaque && often(55)) fade(random, w, h, pixels);
    if (simple) for (let i = 0; i < pixels.length; i++) pixels[i] = (pixels[i] & 0xffffff | (pixels[i] >>> 24 > 127 ? 0xff000000 : 0)) >>> 0;
    return { w, h, pixels };
}

/** How a picture looks with this orientation (EXIF, 1 to 8) */
export function turned({ w, h, pixels }, orientation = 1) {
    if (orientation === 1) return { w, h, pixels };
    const [W, H] = orientation > 4 ? [h, w] : [w, h], out = new Uint32Array(w * h);
    for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
        const [column, row] = [, , [w - 1 - x, y], [w - 1 - x, h - 1 - y], [x, h - 1 - y], [y, x], [y, h - 1 - x], [w - 1 - y, h - 1 - x], [w - 1 - y, x]][orientation];
        out[y * W + x] = pixels[row * w + column];
    }
    return { w: W, h: H, pixels: out };
}

/** What people see: a color behind alpha 0 doesn't count. */
export const seen = pixels => pixels.map(p => p < 0x1000000 ? 0 : p);
