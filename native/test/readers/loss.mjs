// How to compare a picture with losses with its source, so that all rules of native/proofs/Spec/Loss.lean hold. This only
// looks for a way and calculates with floating point numbers. native/proofs/Judge.lean checks what it finds with exact
// fractions. So a mistake here can't make a wrong result right, but only hide a way that would do.

const floats = n => new Float64Array(n), within = (v, low, high) => Math.min(high, Math.max(low, v));
const sum = (n, f) => { let all = 0; for (let i = 0; i < n; i++) all += f(i); return all; };
const LIGHT = [0.2126, 0.7152, 0.0722], DARKEST = -16 * 255 / 219, BRIGHTEST = 239 * 255 / 219;
const bright = (r, g, b) => 0.299 * r + 0.587 * g + 0.114 * b, tint = (r, g, b) => { const y = bright(r, g, b); return [128 + (b - y) / 1.772, 128 + (r - y) / 1.402]; };
/** How far the colors of a pixel are from its brightness: red, green and blue */
const apart = (blue, red) => { const r = 1.402 * (red - 128), b = 1.772 * (blue - 128); return [r, -(0.299 * r + 0.114 * b) / 0.587, b]; };

// The steps of the standard (T.81, Annex K), for brightness and for colors
const TABLES = [[
    16, 11, 10, 16, 24, 40, 51, 61, 12, 12, 14, 19, 26, 58, 60, 55, 14, 13, 16, 24, 40, 57, 69, 56, 14, 17, 22, 29, 51, 87, 80, 62,
    18, 22, 37, 56, 68, 109, 103, 77, 24, 35, 55, 64, 81, 104, 113, 92, 49, 64, 78, 87, 103, 121, 120, 101, 72, 92, 95, 98, 112, 100, 103, 99], [
    17, 18, 24, 47, 99, 99, 99, 99, 18, 21, 26, 66, 99, 99, 99, 99, 24, 26, 56, 99, 99, 99, 99, 99, 47, 66, 99, 99, 99, 99, 99, 99, ...Array(32).fill(99)]];
const halfSteps = (quality, color) => TABLES[+color].map(step => within(step * (quality < 50 ? 50 / quality : 2 - quality / 50), 1, 255) / 2);
const allowance = quality => Math.max(1.5, 1 + (100 - quality) / 10);

/* ---- Waves ---- */

const WAVES = Array.from({ length: 64 }, (_, i) => (i >> 3 ? 0.5 : Math.SQRT1_2 / 2) * Math.cos((2 * (i & 7) + 1) * (i >> 3) * Math.PI / 16)), half = floats(64);
/** The waves of 64 values, or with `back` the values of 64 waves */
function transform(from, to, back) {
    const wave = back ? (u, x) => WAVES[8 * x + u] : (u, x) => WAVES[8 * u + x];
    for (let y = 0; y < 8; y++) for (let u = 0; u < 8; u++) half[8 * y + u] = sum(8, x => from[8 * y + x] * wave(u, x));
    for (let v = 0; v < 8; v++) for (let u = 0; u < 8; u++) to[8 * v + u] = sum(8, y => half[8 * y + u] * wave(v, y));
}

/* ---- The source ---- */

/** The groups of 2 × 2 pixels whose color a pixel shows, and how many sixteenths of each one */
function shown(x, y, across, down) {
    const next = (i, n) => within((i >> 1) + (i & 1 ? 1 : -1), 0, n - 1), [i, j, a, b] = [x >> 1, y >> 1, next(x, across), next(y, down)], all = new Map();
    for (const [column, row, part] of [[i, j, 9], [a, j, 3], [i, b, 3], [a, b, 1]]) { const at = row * across + column; all.set(at, (all.get(at) ?? 0) + part); }
    return [...all];
}
const mixed = (planes, groups) => groups.map((_, i) => i).reduce((out, i) => { planes.forEach((plane, k) => out[k][i] = groups[i].reduce((all, [at, part]) => all + part * plane[at], 0) / 16); return out; }, planes.map(() => floats(groups.length)));

/** What the source wants (`Reference` in Loss.lean): { w, h, pixels } with 4 bytes for each pixel, or { w, h, levels } with red, green and blue of an
 * opaque one, which can have fractions and go beyond 0 and 255. shared: blue and red of each 2 × 2 pixels, if these aren't the means of the pixels */
function reference({ w, h, pixels, levels, shared }) {
    const n = w * h, across = w + 1 >> 1, down = h + 1 >> 1, groups = Array.from({ length: n }, (_, i) => shown(i % w, Math.floor(i / w), across, down));
    const color = levels ? i => levels.subarray(3 * i, 3 * i + 3) : i => [pixels[4 * i], pixels[4 * i + 1], pixels[4 * i + 2]], seen = Float64Array.from({ length: n }, (_, i) => levels ? 1 : pixels[4 * i + 3] / 255), part = floats(across * down);
    groups.forEach((all, i) => all.forEach(([at, sixteenths]) => part[at] = Math.max(part[at], seen[i] * Math.min(1, sixteenths / 9))));
    const y = Float64Array.from({ length: n }, (_, i) => bright(...color(i))), own = [0, 1].map(k => Float64Array.from({ length: n }, (_, i) => tint(...color(i))[k]));
    const means = Array.from({ length: across * down }, (_, at) => {
        const around = far => {
            const all = [], x = 2 * (at % across), y = 2 * Math.floor(at / across);
            for (let j = Math.max(0, y - far); j < Math.min(h, y + 2 + far); j++) for (let i = Math.max(0, x - far); i < Math.min(w, x + 2 + far); i++) if (seen[j * w + i]) all.push(j * w + i);
            return all;
        };
        const group = around(0), all = Math.max(0, ...group.map(i => seen[i])) < part[at] - 1e-12 ? around(1) : group, weight = all.reduce((sum, i) => sum + seen[i], 0);
        if (!weight) return [[128, 128], [128, 128]];
        const mean = (f, g) => tint(...[0, 1, 2].map(k => g(all.reduce((sum, i) => sum + seen[i] * f(color(i)[k]), 0) / weight)));
        return [shared?.length ? shared.subarray(2 * at, 2 * at + 2) : mean(v => v, v => v), mean(v => v * v, Math.sqrt)];
    });
    // The stronger one of both means. If they are about as strong, one rule decides for the whole picture.
    const strength = ([blue, red]) => Math.hypot(blue - 128, red - 128), close = means.map(([mean, light]) => Math.abs(strength(mean) - strength(light)) <= 2 && Math.hypot(mean[0] - light[0], mean[1] - light[1]) > 1e-9);
    const strong = (close.some(v => v) ? [0, 1, 2] : [0]).map(tie => {
        const colors = means.map(([mean, light], at) => tie && close[at] ? [mean, light][tie - 1] : strength(light) < strength(mean) ? mean : light), planes = [0, 1].map(k => Float64Array.from(colors, c => c[k])), each = mixed(planes, groups);
        const lit = Float64Array.from({ length: n }, (_, i) => {
            const away = apart(each[0][i], each[1][i]), m = sum(3, k => LIGHT[k] * away[k]);
            return within(Math.sqrt(Math.max(0, sum(3, k => LIGHT[k] * (color(i)[k] ** 2 - away[k] ** 2)) + m * m)) - m, DARKEST, BRIGHTEST);
        });
        return { tie, planes, lit };
    });
    return { w, h, across, down, groups, seen, part, y, own, mean: [0, 1].map(k => Float64Array.from(means, m => m[0][k])), strong };
}

/* ---- Squares ---- */

/** A plane of the source with what the file has for it. from, to: what each of its values may stand for. uneven: squared errors that it has besides */
const plane = (w, h, seen, color, want, { value, from = value, to = value, uneven }) => ({ w, h, seen, color, want, value, from, to, uneven });

/** The eight colors whose channels are 0 or 255, as brightness, blue and red. Each other ground is between them, and so are all errors on it (`grounds` in Loss.lean) */
export const GROUNDS = Array.from({ length: 8 }, (_, i) => [i & 1, i >> 1 & 1, i >> 2].map(v => 255 * v)).map(c => [bright(...c), ...tint(...c)]);
const mayBecome = (before, now) => now === before || before > 0 && before < 255 && now > 0 && now < 255 && Math.abs(now - before) <= 8;
/** What a changed opacity does to each value of a plane (`Change` in Loss.lean): `now` is what one sees of it after that, and `spread` how different the changes of the pixels are that share it */
function opacityOf({ seen, part, across, down }, w, h, file) {
    if (!file.alpha) return null;
    const now = Float64Array.from(file.alpha, v => v / 255); if (now.every((v, i) => v === seen[i])) return null;
    const shared = floats(across * down), spread = floats(across * down);
    for (let at = 0; at < across * down; at++) {
        const all = []; for (const [i, j] of [[0, 0], [1, 0], [0, 1], [1, 1]]) { const x = 2 * (at % across) + i, y = 2 * Math.floor(at / across) + j; if (x < w && y < h) all.push(now[y * w + x] - seen[y * w + x]); }
        const mean = all.reduce((a, b) => a + b, 0) / all.length; shared[at] = part[at] + mean; spread[at] = all.reduce((a, b) => a + (b - mean) ** 2, 0) / all.length;
    }
    return { each: { now }, shared: { now: shared, spread } };
}

const errors = floats(64), low = floats(64), high = floats(64), waves = floats(64), wanted = floats(64), closer = floats(64);
const TRIES = 60, ENOUGH = 0.9999;   // The exact judge has no room for rounding.
/** The errors of a square, chosen so that rules 1 and 2 hold, if that is possible. need: how much of the limits of these rules it takes. lost and
 * allowed: both sides of rule 3. With a `ground`, it's about what one sees in front of that, for the values `taken` and another opacity. */
function square({ w, h, seen, color, want, value, from, to, uneven }, x0, y0, quality, ground, taken, { now, spread } = {}) {
    const a = allowance(quality), at = i => Math.min(h - 1, y0 + (i >> 3)) * w + Math.min(w - 1, x0 + (i & 7)), inside = i => x0 + (i & 7) < w && y0 + (i >> 3) < h, steps = halfSteps(quality, color);
    let free = false, n = 0, m = 0, some = false, besides = 0;
    for (let i = 0; i < 64; i++) {
        const k = at(i), o = seen[k];
        wanted[i] = o * (want[k] - 128);
        if (ground !== undefined && inside(i)) {
            low[i] = high[i] = errors[i] = o ? now[k] * taken[i] - o * want[k] - (now[k] - o) * ground : 0;
            n += o * o; m++; besides += o && spread ? spread[k] * (taken[i] - ground) ** 2 : 0;
        } else if (inside(i)) {
            [low[i], high[i], errors[i]] = o ? [o * (from[k] - want[k]), o * (to[k] - want[k]), o * (within(want[k], from[k], to[k]) - want[k])] : [0, 0, 0];
            free ||= low[i] < high[i]; n += o * o; m++; besides += uneven?.[k] ?? 0;
        } else { [low[i], high[i], errors[i]] = [-1000, 1000, 0]; free = true; }
        some ||= errors[i] !== 0;
    }
    transform(wanted, wanted);
    const rounding = Float64Array.from(wanted, (v, k) => k && Math.min(Math.abs(v), steps[k])), v = sum(64, k => rounding[k] ** 2), most = 8 + (1.75 * a - 1) * Math.sqrt(m), allowed = (Math.sqrt(v) + a * Math.sqrt(n)) ** 2;
    const judged = () => {
        transform(errors, waves);
        const mean = Math.abs(waves[0]) / 8 / a, left = Math.sqrt(sum(64, k => Math.max(0, Math.abs(waves[k]) - rounding[k]) ** 2) + besides);
        return { need: Math.max(mean, left / most), errors: errors.slice(), lost: sum(64, i => inside(i) ? errors[i] ** 2 : 0) + besides, allowed };
    };
    let best = judged();
    // Take away what is too much for the rounding, and then what no value can stand for, and so on.
    for (let t = 0; some && free && t < TRIES && best.need > ENOUGH; t++) {
        for (let k = 0; k < 64; k++) waves[k] = within(waves[k], -rounding[k], rounding[k]);
        transform(waves, closer, true);
        for (let i = 0; i < 64; i++) errors[i] = within(closer[i], low[i], high[i]);
        const next = judged();
        if (next.need < best.need) best = next;
    }
    return best;
}

/* ---- The whole picture ---- */

const u32 = (...values) => Buffer.from(Int32Array.from(values).buffer), ONE = 1 << 16;
const list = all => Buffer.concat([u32(all.length), ...all]);

/** The values of a file as `judge --values` writes them: what each sample may stand for */
export function valuesOf(bytes) {
    const [kind, shared, w, h] = new Int32Array(bytes.buffer.slice(bytes.byteOffset, bytes.byteOffset + 16)), n = w * h;
    if (kind === 3) {
        const all = new Int32Array(bytes.buffer.slice(bytes.byteOffset + 16, bytes.byteOffset + bytes.length));
        return { kind, w, h, screens: Array.from({ length: shared }, (_, i) => Float64Array.from(all.subarray(3 * n * i, 3 * n * (i + 1)), v => v / ONE)) };
    }
    const size = shared ? (w + 1 >> 1) * (h + 1 >> 1) : n;
    if (!kind) return { kind, w, h };
    const planes = [[16, n], [16 + n, size], [16 + n + size, size]].map(([at, size], k) => {
        const samples = bytes.subarray(at, at + size), jpeg = kind === 2, value = Float64Array.from(samples, v => jpeg ? v : k ? 128 + (v - 128) * 255 / 224 : (v - 16) * 255 / 219);
        return jpeg ? { value, from: value.map(v => v === 0 ? -1000 : v), to: value.map(v => v === 255 ? 1000 : v) } : { value };
    });
    // Without alpha, all of it is opaque.
    const end = 16 + n + 2 * size, alpha = kind === 1 ? bytes.length > end ? bytes.subarray(end, end + n) : new Uint8Array(n).fill(255) : undefined;
    return { kind, shared: Boolean(shared), w, h, planes, alpha };
}

/** The picture made from the planes of a source as `judge --planes` writes it, or undefined if there is none */
export function planesOf(bytes, w, h) {
    const all = Float64Array.from(new Int32Array(bytes.buffer.slice(bytes.byteOffset, bytes.byteOffset + bytes.length)), v => v / ONE);
    return bytes.length ? { w, h, levels: all.subarray(0, 3 * w * h), shared: all.subarray(3 * w * h) } : undefined;
}

/** A way to compare a file with its source, as Judge.lean reads it, and how much of its limits the file needs. If none is found, this is the best of all.
 * source: { w, h, pixels } with 4 bytes for each pixel, or what planesOf() gives. In front of white if the file is a JPEG file. file: from valuesOf(), and the pixels of a file without losses */
export function compare(source, file, quality) {
    const { w, h, across, down, groups, seen, part, y, own, mean, strong } = reference(source);
    const pixels = (value, k) => plane(w, h, seen, k > 0, k ? own[k - 1] : y, value);
    /** Brightness that is stored behind white or black. What all white pixels have in common is no error. */
    const beyond = (want, value) => {
        const common = (at, more) => { let least = Infinity; y.forEach((v, i) => { if (seen[i] && Math.abs(v - at) < 1e-9) least = Math.min(least, Math.max(0, more(value[i]))); }); return least < Infinity ? least : 0; };
        const white = common(255, v => v - 255), black = common(0, v => -v);
        return want.map((v, i) => Math.abs(y[i] - 255) < 1e-9 && v > 255 - 1e-9 ? Math.max(v, 255 + white) : Math.abs(y[i]) < 1e-9 && v < 1e-9 ? Math.min(v, -black) : v);
    };
    const tries = [];   // each with its number for `tie`, `apart`, and the planes for the ways 0, 1 and 2
    if (!file.kind) {
        file = { ...file, alpha: source.pixels && Uint8Array.from({ length: w * h }, (_, i) => file.pixels[4 * i + 3]) };
        const colors = i => file.pixels.subarray(4 * i, 4 * i + 3), values = [y.map((_, i) => bright(...colors(i))), ...[0, 1].map(k => y.map((_, i) => tint(...colors(i))[k]))];
        tries.push({ tie: 0, ways: [values.map((value, k) => pixels({ value }, k))] });
    } else {
        const [light, ...tints] = file.planes, each = file.shared ? mixed(tints.map(p => p.value), groups) : null;
        // Behind white and black, other brightness shows the same screen.
        const away = i => apart(...(each ?? tints.map(p => p.value)).map(p => p[i])), { value } = light;
        const free = file.kind === 2 ? light : { value, from: value.map((v, i) => v <= -Math.max(...away(i)) ? -1000 : v >= 255 - Math.min(...away(i)) ? 255 - Math.min(...away(i)) : v),
            to: value.map((v, i) => v >= 255 - Math.min(...away(i)) ? 1000 : v <= -Math.max(...away(i)) ? -Math.max(...away(i)) : v) };
        const shared = (want, colors) => [plane(w, h, seen, false, beyond(want, value), free), ...tints.map((t, k) => plane(across, down, part, true, colors[k], t))];
        const first = [plane(w, h, seen, false, beyond(y, value), free), ...(each ? each.map((value, k) => pixels({ value }, k + 1)) : tints.map((t, k) => pixels(t, k + 1)))];
        for (const { tie, planes, lit } of file.shared ? strong : [{ tie: 0 }]) tries.push({ tie, ways: file.shared ? [first, shared(y, mean), shared(lit, planes)] : [first] });
        // The same screen with a color for each pixel, after everything was cut off
        const screen = Array.from(value, (v, i) => away(i).map(a => within(v + a, 0, 255)));
        tries.push({ tie: 0, apart: 1, ways: [[Float64Array.from(screen, c => bright(...c)), ...[0, 1].map(k => Float64Array.from(screen, c => tint(...c)[k]))].map((value, k) => pixels({ value }, k))] });
    }
    const found = choose(tries, w, h, quality, opacityOf({ seen, part, across, down }, w, h, file));
    return file.alpha && !file.alpha.every((now, i) => mayBecome(Math.round(255 * seen[i]), now)) ? { ...found, need: Infinity } : found;
}

/** The same for a screen of an animation (`shownPlanes` in Loss.lean). screen: red, green and blue of each pixel, not rounded */
export function compareScreen(source, screen, quality) {
    const { w, h, across, down, groups, seen, part, y, own, mean, strong } = reference(source), n = w * h;
    const split = colors => { const planes = [0, 1, 2].map(() => floats(n)); for (let i = 0; i < n; i++) { const c = colors(i); planes[0][i] = bright(...c); [planes[1][i], planes[2][i]] = tint(...c); } return planes; };
    const now = split(i => screen.subarray(3 * i, 3 * i + 3)), alone = [y, ...own], first = now.map((value, k) => plane(w, h, seen, k > 0, alone[k], { value }));
    const shared = (light, tints) => {
        const each = mixed(tints, groups), still = split(i => apart(each[0][i], each[1][i]).map(v => within(light[i] + v, 0, 255)));
        const far = (planes, i) => (now[0][i] - planes[0][i]) ** 2 + (now[1][i] - planes[1][i]) ** 2 + (now[2][i] - planes[2][i]) ** 2, nearer = Uint8Array.from({ length: n }, (_, i) => far(alone, i) <= far(still, i));
        return still.map((want, k) => {
            if (!k) return plane(w, h, seen, false, want, { value: want.map((v, i) => nearer[i] ? v + now[0][i] - y[i] : now[0][i]) });
            const [reference, value, uneven] = [0, 1, 2].map(() => floats(across * down));
            for (let at = 0; at < across * down; at++) {
                const x = 2 * (at % across), y = 2 * Math.floor(at / across), all = [];
                for (let j = y; j < Math.min(h, y + 2); j++) for (let i = x; i < Math.min(w, x + 2); i++) if (seen[j * w + i]) all.push(j * w + i);
                const weight = list => list.reduce((sum, i) => sum + seen[i], 0), of = (list, f) => list.reduce((sum, i) => sum + seen[i] * f(i), 0), error = (i, own) => now[k][i] - (own ? alone[k][i] : want[i]);
                reference[at] = value[at] = all.length ? of(all, i => want[i]) / weight(all) : 128;
                if (!all.length) continue;
                const own = of(all, i => far(alone, i)) <= of(all, i => far(still, i)), together = of(all, i => error(i, own)) / weight(all);
                value[at] += together;
                uneven[at] = part[at] ** 2 * Math.max(0, of(all, i => error(i, nearer[i]) ** 2) / weight(all) - together ** 2);
            }
            return plane(across, down, part, true, reference, { value, uneven });
        });
    };
    return choose(strong.map(({ tie, planes, lit }) => ({ tie, ways: [first, shared(y, mean), shared(lit, planes)] })), w, h, quality);
}

/** The best one of these tries, with a way for each part. opacity: what `opacityOf()` found. Then the rules have to hold on all grounds, with the same ways */
function choose(tries, w, h, quality, opacity) {
    const parts = (w + 15 >> 4) * (h + 15 >> 4), columns = w + 15 >> 4;
    const grounded = s => {
        const { p, x, y, k } = s, here = opacity && (p.w === w && p.h === h ? opacity.each : opacity.shared); let moved = false;
        for (let i = 0; here && i < 64 && !moved; i++) { const a = x + (i & 7), b = y + (i >> 3), at = b * p.w + a; moved = a < p.w && b < p.h && (here.now[at] !== p.seen[at] || here.spread?.[at] > 0); }
        if (!moved) return s;
        const taken = Float64Array.from({ length: 64 }, (_, i) => { const a = x + (i & 7), b = y + (i >> 3), at = b * p.w + a; return a >= p.w || b >= p.h ? 0 : p.seen[at] ? p.want[at] + s.errors[i] / p.seen[at] : p.value[at]; });
        const on = GROUNDS.map(g => square(p, x, y, quality, g[k], taken, here)); return { ...s, need: Math.max(...on.map(o => o.need)), lost: Math.max(...on.map(o => o.lost)), on };
    };
    /** The sums of rule 3 for a plane, as a share of what is allowed: the largest one of all grounds */
    const sumOf = own => { const allowed = own.reduce((sum, s) => sum + s.allowed, 0); return Math.max(...(opacity ? GROUNDS : [0]).map((_, g) => { const lost = own.reduce((sum, s) => sum + (s.on?.[g] ?? s).lost, 0); return lost && lost / allowed; })); };
    let best;
    for (const { tie, apart = 0, ways } of tries) {
        const chosen = Array.from({ length: parts }, (_, at) => ways.map((planes, way) => {
            const squares = planes.flatMap((p, k) => {
                const side = p.w === w && p.h === h ? 2 : 1;
                return [0, 1, 2, 3].slice(0, side * side).map(i => [8 * (side * (at % columns) + i % side), 8 * (side * Math.floor(at / columns) + Math.floor(i / side))]).filter(([x, y]) => x < p.w && y < p.h)
                    .map(([x, y]) => grounded({ k, p, x, y, ...square(p, x, y, quality) }));
            });
            const share = Math.max(...[0, 1, 2].map(k => sumOf(squares.filter(s => s.k === k))));
            return { way, squares, need: Math.max(1, ...squares.map(s => s.need)), share };
        }).reduce((a, b) => b.need < a.need || b.need === a.need && b.share < a.share ? b : a));
        const squares = chosen.flatMap(c => c.squares), rule3 = [0, 1, 2].map(k => Math.sqrt(sumOf(squares.filter(s => s.k === k))));
        const need = Math.max(...squares.map(s => s.need), ...rule3);
        if (!best || need < best.need) best = { need, tie, apart, chosen, squares };
        if (need <= 1) break;
    }
    // Everything that is different from the file: whole multiples of 2^-16
    const changes = [], behind = [];
    for (const { k, p, x, y, errors, on } of best.squares) {
        errors.forEach((error, i) => {
            if (x + (i & 7) >= p.w || y + (i >> 3) >= p.h) return;
            const at = (y + (i >> 3)) * p.w + x + (i & 7), taken = p.seen[at] ? p.want[at] + error / p.seen[at] : p.value[at];
            if (Math.abs(taken - p.value[at]) * ONE > 0.5) changes.push(u32(k, at, within(Math.round(taken * ONE), Math.ceil(p.from[at] * ONE), Math.floor(p.to[at] * ONE))));
        });
        // Each ground has its own errors behind the edge.
        (opacity ? GROUNDS : [0]).forEach((_, n) => {
            const out = (on?.[n].errors ?? errors).map((error, i) => x + (i & 7) >= p.w || y + (i >> 3) >= p.h ? Math.round(error * ONE) : 0);
            if (out.some(v => v)) behind.push(Buffer.concat([u32(3 * n + k, x, y), list([...out].map(v => u32(v)))]));
        });
    }
    const choice = Buffer.concat([u32(best.tie), u32(columns, h + 15 >> 4), Buffer.from(best.chosen.map(c => c.way)), u32(best.apart), list(changes), list(behind)]);
    return { need: best.need, choice };
}
