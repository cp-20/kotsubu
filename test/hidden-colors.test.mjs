// Pixels next to hidden ones have the right colors. A decoder enlarges the colors of a lossy file smoothly, so
// what nobody sees gets into the pixels at its edge.
import assert from "node:assert/strict";
import { deflateSync } from "node:zlib";
import { test } from "node:test";
import { convert } from "kotsubu";
import { chunk } from "./inputs.mjs";
import { gifOf, gifScreens, pngScreens, random } from "./screens.mjs";

const SIDE = 160;

// Areas with one strong color each, and some noise in their brightness: `kind` says which color
const COLORS = [[40, 40, 230], [230, 210, 20], [220, 30, 40], [30, 190, 60]], NOISE = 8;
const areas = some => {
    const [tall, wide] = [8 + some(24), 8 + some(24)];
    return (x, y) => (Math.floor(x / wide) + 2 * Math.floor(y / tall)) % 4;
};
const colorOf = (kind, noise) => COLORS[kind].map(c => Math.min(255, c + 3 * noise));

// Shapes at the edges of macroblocks, or anywhere
const shapes = (some, exact) => Array.from({ length: 5 }, () => {
    const round = !exact && some(2), step = exact ? 16 : some(3) ? 1 : 8, size = exact ? 16 + 16 * some(3) : 16 + some(40), at = () => some((SIDE - size) / step) * step, [x, y] = [at(), at()];
    return (px, py) => round ? (px - x - size / 2) ** 2 + (py - y - size / 2) ** 2 < size * size / 4 : px >= x && px < x + size && py >= y && py < y + size;
});

const pngOf = pixels => {
    const rows = Buffer.alloc((4 * SIDE + 1) * SIDE), head = Buffer.alloc(13);
    for (let y = 0; y < SIDE; y++) pixels.copy(rows, y * (4 * SIDE + 1) + 1, 4 * y * SIDE, 4 * (y + 1) * SIDE);
    head.writeUInt32BE(SIDE, 0);
    head.writeUInt32BE(SIDE, 4);
    head.set([8, 6], 8);
    return Buffer.concat([Buffer.from("89504e470d0a1a0a", "hex"), chunk("IHDR", head), chunk("IDAT", deflateSync(rows)), chunk("IEND")]);
};

// The squares of the errors of both colors, for seen pixels next to hidden ones, and for all others
const errors = () => ({ near: { sum: 0, n: 0, most: 0 }, others: { sum: 0, n: 0, most: 0 } });
const chroma = (p, at) => [-0.169 * p[at] - 0.331 * p[at + 1] + 0.5 * p[at + 2], 0.5 * p[at] - 0.419 * p[at + 1] - 0.081 * p[at + 2]];
function add(all, shown, wanted, seen, kindAt) {
    for (let y = 1; y < SIDE - 1; y++)
        for (let x = 1; x < SIDE - 1; x++) {
            if (!seen(x, y)) continue;
            let near = false, flat = true;
            for (let v = -4; v <= 4; v++)
                for (let u = -4; u <= 4; u++) {
                    if (Math.max(Math.abs(u), Math.abs(v)) < 2 && !seen(x + u, y + v)) near = true;
                    // A hidden sample can have the color of 2 × 2 pixels on its other side, up to four pixels away.
                    if (kindAt(x + u, y + v) !== kindAt(x, y)) flat = false;
                }
            if (!flat) continue;
            const at = 4 * (y * SIDE + x), [a, b] = [chroma(shown, at), chroma(wanted, at)], into = near ? all.near : all.others;
            for (const d of [a[0] - b[0], a[1] - b[1]]) {
                into.sum += d * d;
                into.n++;
                into.most = Math.max(into.most, Math.abs(d));
            }
        }
}
function judge({ near, others }, name) {
    const [a, b] = [near, others].map(e => Math.sqrt(e.sum / e.n));
    assert(near.n > 1000 && others.n > 1000, `${name}: ${near.n} and ${others.n} values are not enough`);
    assert(a < 1.5 * b + 1 && near.most < others.most + 12,
        `${name}: next to hidden pixels, colors are off by ${a.toFixed(2)} on average and up to ${near.most.toFixed(0)}, elsewhere by ${b.toFixed(2)} and up to ${others.most.toFixed(0)}`);
}

test("transparent pixels of a still picture don't change the colors next to them", async () => {
    const all = errors();
    for (let seed = 1; seed <= 12; seed++) {
        const some = random(seed), kind = areas(some), shape = shapes(some), seen = (x, y) => shape.some(is => is(x, y)), pixels = Buffer.alloc(4 * SIDE * SIDE);
        for (let y = 0; y < SIDE; y++)
            for (let x = 0; x < SIDE; x++) if (seen(x, y)) pixels.set([...colorOf(kind(x, y), some(NOISE)), 255], 4 * (y * SIDE + x));
        const { data } = await convert(pngOf(pixels), { quality: 85 });
        assert(Buffer.from(data).includes("VP8 "), "the result has no losses");
        add(all, pngScreens((await convert(data, { format: "png" })).data)[0], pixels, seen, kind);
    }
    judge(all, "still pictures");
});

test("what a frame of an animation keeps doesn't change the colors next to it", async () => {
    const all = errors(), palette = COLORS.flatMap((_, kind) => Array.from({ length: NOISE }, (_, noise) => colorOf(kind, noise)));
    for (let seed = 1; seed <= 8; seed++) {
        const some = random(seed), kinds = Array.from({ length: 4 }, () => areas(some)), full = kind => ({ x: 0, y: 0, w: SIDE, h: SIDE, delay: 10, gone: 1,
            indices: Uint8Array.from({ length: SIDE * SIDE }, (_, i) => NOISE * kind(i % SIDE, Math.floor(i / SIDE)) + some(NOISE)) });
        // Each frame paints some shapes, and all others stay.
        const frames = [full(kinds[0])], changes = [undefined];
        for (const kind of kinds.slice(1)) {
            const shape = shapes(some, some(4)), next = full(kind), last = frames.at(-1).indices, changed = (x, y) => shape.some(is => is(x, y));
            next.indices.forEach((_, i) => { if (!changed(i % SIDE, Math.floor(i / SIDE))) next.indices[i] = last[i]; });
            frames.push(next);
            changes.push(changed);
        }
        const wanted = gifScreens(SIDE, SIDE, palette, frames), { data } = await convert(gifOf(SIDE, SIDE, palette, frames), { quality: 85 });
        assert(Buffer.from(data).includes("ALPH"), "no frame keeps anything");
        const shown = pngScreens((await convert(data, { format: "png" })).data, frames.map(f => 10 * f.delay));
        changes.forEach((changed, k) => {
            if (changed) add(all, shown[k], wanted[k], changed, (x, y) => Math.floor(frames[k].indices[Math.min(SIDE - 1, y) * SIDE + Math.min(SIDE - 1, x)] / NOISE));
        });
    }
    judge(all, "animations");
});
