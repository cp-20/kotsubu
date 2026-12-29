// Make an example smaller as long as it still fails: fewer frames, smaller sides, no choices, simpler colors, and then pixel by pixel.

const crop = (example, left, top, w, h) => ({
    ...example, w, h, frames: example.frames.map(f => {
        const x0 = Math.max(f.x, left), y0 = Math.max(f.y, top), x1 = Math.min(f.x + f.w, left + w), y1 = Math.min(f.y + f.h, top + h);
        if (x1 <= x0 || y1 <= y0) return null;
        const pixels = new Uint32Array((x1 - x0) * (y1 - y0));
        for (let y = y0; y < y1; y++) pixels.set(f.pixels.subarray((y - f.y) * f.w + x0 - f.x, (y - f.y) * f.w + x1 - f.x), (y - y0) * (x1 - x0));
        return { ...f, x: x0 - left, y: y0 - top, w: x1 - x0, h: y1 - y0, pixels };
    }).filter(Boolean),
});
const withPixels = (example, i, pixels) => ({ ...example, frames: example.frames.map((f, k) => k === i ? { ...f, pixels } : f) });

/** Smaller examples, the ones that save most first */
function* smaller(example) {
    const { w, h, frames, source, options } = example, { [0]: first } = frames;
    if (frames.length > 1) for (let i = frames.length - 1; i >= 0; i--) {
        const rest = frames.filter((_, k) => k !== i);
        // A file with a single frame isn't an animation.
        if (rest.length > 1) yield { ...example, frames: rest };
    }
    for (const part of [2, 4, 8, 16, 64, 1024]) {
        const [a, b] = [w, h].map(n => Math.ceil(n / part));
        if (w > 1 && (part === 2 || w >= part)) yield crop(example, a, 0, w - a || 1, h), yield crop(example, 0, 0, w - a || 1, h);
        if (h > 1 && (part === 2 || h >= part)) yield crop(example, 0, b, w, h - b || 1), yield crop(example, 0, 0, w, h - b || 1);
    }
    if (w > 1) yield crop(example, 1, 0, w - 1, h), yield crop(example, 0, 0, w - 1, h);
    if (h > 1) yield crop(example, 0, 1, w, h - 1), yield crop(example, 0, 0, w, h - 1);
    if (source?.kind && Object.keys(source).length + (source.kind !== "png") > 1) {
        if (["png", "gif", "bmp", "tiff", "webp"].includes(source.kind)) yield { ...example, source: { kind: "png" } };
        for (const key of Object.keys(source)) if (key !== "kind") { const { [key]: _, ...rest } = source; yield { ...example, source: rest }; }
    }
    for (const [key, value] of Object.entries(options)) {
        const { [key]: _, ...rest } = options;
        yield { ...example, options: rest };
        if (key === "width" || key === "height") for (const less of [1, value >> 1, value - 1]) if (less > 0 && less < value) yield { ...example, options: { ...options, [key]: less } };
    }
    // A drawing is a list of parts.
    if (source?.parts?.length > 1) for (const i of source.parts.keys()) yield { ...example, source: { ...source, parts: source.parts.filter((_, k) => k !== i) } };
    if (example.plays) yield { ...example, plays: 0 };
    for (const [i, f] of frames.entries()) for (const [key, value] of [["gone", 0], ["blend", false], ["time", 20]]) if (f[key] && f[key] !== value) yield { ...example, frames: frames.map((g, k) => k === i ? { ...g, [key]: value } : g) };
    // Colors: all but one at once, one after the other, and then simple ones
    for (const [i, { pixels }] of frames.entries()) {
        const counts = new Map();
        for (const p of pixels) counts.set(p, (counts.get(p) ?? 0) + 1);
        const colors = [...counts].sort((a, b) => b[1] - a[1]).map(([p]) => p), [most] = colors, others = colors.slice(1);
        for (let size = others.length; size > 0; size = size > 1 ? size >> 1 : 0) for (let at = 0; at < others.length && at < 40 * size; at += size) {
            const gone = new Set(others.slice(at, at + size));
            yield withPixels(example, i, pixels.map(p => gone.has(p) ? most : p));
        }
        if (colors.length < 40) for (const c of colors) for (const simple of [0xff000000, 0, 0xffffffff, (c | 0xff000000) >>> 0, (c & 0xff000000) >>> 0]) {
            const rank = p => [0xff000000, 0, 0xffffffff].indexOf(p) + 1 || 4 + (p < 0xff000000) + (p % 2 ** 24 > 0);
            if (c !== simple && rank(simple) < rank(c)) yield withPixels(example, i, pixels.map(p => p === c ? simple : p));
        }
        // Slopes, which have a short text. Alpha stays as it is.
        const length = colors.length > 8 ? textOf(pixels).length : 0, { w: across } = frames[i];
        if (length) for (const step of [0x10101, 0x10001, 0x30201]) for (const down of [0, 1, 3]) {
            const next = pixels.map((p, k) => { const v = k % across + down * Math.floor(k / across); return ((p & 0xff000000 | [0, 8, 16].reduce((all, b) => all | (v * (step >> b & 255) & 255) << b, 0)) >>> 0); });
            if (textOf(next).length < length) yield withPixels(example, i, next);
        }
        // Pixels that become the most common color, many at once and then fewer
        const places = [...pixels.keys()].filter(k => pixels[k] !== most);
        for (let size = places.length; size > 0; size = size > 1 ? size >> 1 : 0) for (let at = 0; at < places.length && at < 60 * size; at += size) {
            const next = pixels.slice();
            for (const k of places.slice(at, at + size)) next[k] = most;
            yield withPixels(example, i, next);
        }
    }
    if (first && frames.length === 1 && (first.w < w || first.h < h)) yield crop(example, first.x, first.y, first.w, first.h);
}

/** A reason without its numbers and colors */
export const kindOf = why => why?.replace(/\b[0-9a-f]{8}\b|\d+(\.\d+)?/g, "#");

/** The smallest example that we find in this time (ms). `fails` says why an example fails, or nothing. It has to fail for the same reason, or it could end at another mistake. */
export async function shrink(example, fails, time = 20000) {
    const end = Date.now() + time;
    if (!example.frames.length && !example.source.parts) return { example, why: await fails(example), steps: 0 };
    let why = await fails(example), steps = 0;
    const kind = kindOf(why);
    for (let again = true; again && Date.now() < end;) {
        again = false;
        for (const next of smaller(example)) {
            if (Date.now() > end) break;
            if (next.frames.length < Math.min(2, example.frames.length)) continue;
            const reason = await fails(next);
            if (kindOf(reason) !== kind) continue;
            [example, why, again] = [next, reason, true], steps++;
            break;
        }
    }
    return { example, why, steps };
}

/* ---- As text ---- */

const color = p => p === 0 ? "0" : p.toString(16);
/** Pixels as text: colors in hexadecimal numbers with alpha in front, then blue, green and red. "ff000000*9" is nine of them, and "ff000000+10*9" are nine
 *  whose numbers grow by 16. */
export function textOf(pixels) {
    const parts = [];
    for (let i = 0, n; i < pixels.length; i += n) {
        const step = pixels[i + 1] - pixels[i];
        for (n = 1; pixels[i + n] - pixels[i + n - 1] === step;) n++;
        if (step && n < 4) n = 1;
        parts.push(color(pixels[i]) + (n > 1 ? (step ? (step < 0 ? "-" : "+") + Math.abs(step).toString(16) : "") + "*" + n : ""));
    }
    return parts.join(" ");
}
export const pixelsOf = text => Uint32Array.from(text.split(" ").flatMap(part => { const [, c, sign, step = "0", n = "1"] = part.match(/^(\w+)(?:([+-])(\w+))?(?:\*(\d+))?$/); return Array.from({ length: +n }, (_, i) => parseInt(c, 16) + i * (sign === "-" ? -1 : 1) * parseInt(step, 16)); }));

/** A line for examples.mjs */
export function lineOf(name, { w, h, frames, ...rest }) {
    const all = { w, h, frames: frames.map(({ pixels, ...f }) => ({ ...f, pixels: textOf(pixels) })), ...rest };
    return `[${JSON.stringify(name)}, ${JSON.stringify(all).replace(/"([a-z]\w*)":/g, "$1: ").replaceAll(",", ", ")}],`;
}
export const exampleOf = ({ frames, ...rest }) => ({ ...rest, frames: frames.map(f => ({ ...f, pixels: pixelsOf(f.pixels) })) });
