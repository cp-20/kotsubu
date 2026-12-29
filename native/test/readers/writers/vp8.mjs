// A writer for lossy pictures of WebP, which can use everything that RFC 6386 allows in a key frame, and random frames for
// it. The numbers of sections are those of the RFC.
import { readFileSync } from "node:fs";
import { riff as chunk } from "../../../../test/inputs.mjs";
import { chanceFor, many, parts } from "../sources.mjs";

export const random = chanceFor(6386);
const { some, one, between, often } = random;

/* ---- Tables, from our encoder ---- */

const tables = readFileSync(new URL("../../../vp8/tables.h", import.meta.url), "utf8");
function table(name, ...sizes) {
    const values = tables.match(new RegExp(`${name}[^=]*=(.*?);`, "s"))[1].match(/\d+/g).map(Number);
    return sizes.reduceRight(parts, values);
}
export const meanSteps = table("vp8_dc_steps"), waveSteps = table("vp8_ac_steps");
const modeChances = table("vp8_mode_probs", 10, 9), tokenChances = table("vp8_token_probs", 8, 3, 11), updateChances = table("vp8_update_probs", 8, 3, 11);
export const zigzag = [0, 1, 4, 8, 5, 2, 3, 6, 9, 12, 13, 10, 7, 11, 14, 15];
const bands = [0, 1, 2, 3, 6, 4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7];

// Modes for squares of 4 pixels, in the order of the table above, and those for whole macroblocks
export const smallModes = ["dc", "tm", "ve", "he", "rd", "vr", "ld", "vl", "hd", "hu"], modes = ["dc", "v", "h", "tm"];

// For each value in a tree: the numbers of the nodes on its way, and the bits there. Nodes have numbers from the root on,
// and those behind a 0 come first.
function paths(tree) {
    const found = new Map();
    let nodes = 0;
    const visit = (tree, path) => {
        if (!Array.isArray(tree)) return found.set(tree, path);
        const node = nodes++;
        tree.forEach((branch, bit) => visit(branch, [...path, [node, bit]]));
    };
    visit(tree, []);
    return found;
}
const segmentTree = paths([[0, 1], [2, 3]]), brightnessTree = paths(["small", [["dc", "v"], ["h", "tm"]]]), colorTree = paths(["dc", ["v", ["h", "tm"]]]);
const smallTree = paths(["dc", ["tm", ["ve", [["he", ["rd", "vr"]], ["ld", ["vl", ["hd", "hu"]]]]]]]);
const tokenTree = paths(["end", [0, [1, [[2, [3, 4]], [[5, 7], [[11, 19], [35, 67]]]]]]]);
// The chances of the bits behind the tokens that start at these numbers
const extraBits = new Map([[0, []], [1, []], [2, []], [3, []], [4, []], [5, [159]], [7, [165, 145]], [11, [173, 148, 140]], [19, [176, 155, 140, 135]],
    [35, [180, 157, 141, 134, 130]], [67, [254, 254, 243, 230, 196, 177, 153, 140, 133, 130, 129]]]);
export const tokens = [...extraBits.keys()], tokenOf = size => tokens.findLast(start => start <= size);

/* ---- The writer ---- */

// The encoder of section 7
class Bools {
    done = [];
    bottom = 0;      // of the range, without the bytes that are done
    range = 255;
    shifts = 0;      // since the last byte was done
    bool(value, chance = 128) {
        const split = 1 + ((this.range - 1) * chance >> 8);
        if (value) this.bottom += split;
        this.range = value ? this.range - split : split;
        for (; this.range < 128; this.range *= 2) {
            this.bottom *= 2;
            if (++this.shifts === 8) this.byte();
        }
    }

    // The highest byte is done, but a sum can still be too large for it.
    byte() {
        const byte = this.bottom >> 8;
        if (byte > 255) for (let i = this.done.length - 1; ++this.done[i] > 255; i--) this.done[i] = 0;
        this.done.push(byte & 255);
        this.bottom &= 255;
        this.shifts = 0;
    }

    bits(value, chances) {
        chances.forEach((chance, i) => this.bool(value >> chances.length - 1 - i & 1, chance));
    }

    number(value, bits) {
        this.bits(value, Array(bits).fill(128));
    }

    // A flag, and a number if there is one
    optional(value, bits, signed = true) {
        this.bool(value !== null);
        if (value === null) return;
        this.number(Math.abs(value), bits);
        if (signed) this.bool(value < 0);
    }

    path(path, chances) {
        for (const [node, bit] of path) this.bool(bit, chances[node]);
    }

    // All bytes, filled up with zeros. Nothing can follow.
    data() {
        const more = this.shifts > 0;
        this.bottom <<= 8 - this.shifts;
        this.byte();
        return Buffer.from(more ? [...this.done, this.bottom] : this.done);
    }
}

// A frame. Its macroblocks are { segment, skip, mode, small, color, levels }. If `mode` is "small", there are 16 small ones.
// `levels` are lists for 25 squares: Y2 if there is one, 16 of Y, 4 of U and 4 of V. They have the zigzag order, and zeros at
// the end are left out, unless they go to the last place. Numbers that aren't there are null.
export const frame = (w, h, more) => ({
    w, h, macroblocks: [], version: 0, scales: [0, 0], colorSpace: 0, clamping: 0,
    segments: null,             // or { chances (or null), data, absolute, quantizer, level }
    simple: 0, level: 0, sharpness: 0,
    deltas: null,               // none, eight numbers, or an empty list without an update
    partitions: 0,              // as a power of two
    quantizer: [40, null, null, null, null, null], refresh: 0, updates: new Map(), skip: null, ...more,
});
export const segments = more => ({ chances: null, data: true, absolute: false, quantizer: Array(4).fill(null), level: Array(4).fill(null), ...more });
export const columns = f => f.w + 15 >> 4, rows = f => f.h + 15 >> 4;
const each = (a, b, c, d, run) => many(a, i => many(b, j => many(c, k => many(d, n => run(i, j, k, n, ((i * b + j) * c + k) * d + n)))));

// 19.2. Returns the chances for tokens.
function writeHeader(out, f) {
    const { segments: s } = f;
    out.bool(f.colorSpace);
    out.bool(f.clamping);
    out.bool(s);
    if (s) {
        out.bool(s.chances);
        out.bool(s.data);
        if (s.data) {
            out.bool(s.absolute);
            s.quantizer.forEach(value => out.optional(value, 7));
            s.level.forEach(value => out.optional(value, 6));
        }
        s.chances?.forEach(chance => out.optional(chance, 8, false));
    }
    out.bool(f.simple);
    out.number(f.level, 6);
    out.number(f.sharpness, 3);
    out.bool(f.deltas);
    if (f.deltas) {
        out.bool(f.deltas.length);
        f.deltas.forEach(value => out.optional(value, 6));
    }
    out.number(f.partitions, 2);
    out.number(f.quantizer[0], 7);
    f.quantizer.slice(1).forEach(value => out.optional(value, 4));
    out.bool(f.refresh);
    const chances = each(4, 8, 3, 11, (i, j, k, n, at) => {
        const update = f.updates.get(at);
        out.bool(update !== undefined, updateChances[i][j][k][n]);
        if (update !== undefined) out.number(update, 8);
        return update ?? tokenChances[i][j][k][n];
    });
    out.optional(f.skip, 8, false);
    return chances;
}

// 10 and 11
function writeModes(out, f) {
    const above = many(columns(f), () => Array(4).fill("dc"));
    let left;
    f.macroblocks.forEach((m, i) => {
        const column = i % columns(f), up = above[column];
        if (!column) left = Array(4).fill("dc");
        if (f.segments?.chances) out.path(segmentTree.get(m.segment), f.segments.chances.map(chance => chance ?? 255));
        if (f.skip !== null) out.bool(m.skip, f.skip);
        out.path(brightnessTree.get(m.mode), [145, 156, 163, 128]);
        if (m.mode === "small") {
            m.small.forEach((mode, k) => {
                const x = k % 4, y = k >> 2;
                out.path(smallTree.get(mode), modeChances[smallModes.indexOf(up[x])][smallModes.indexOf(left[y])]);
                up[x] = left[y] = mode;
            });
        } else {
            [up, left].forEach(near => near.fill({ dc: "dc", v: "ve", h: "he", tm: "tm" }[m.mode]));
        }
        out.path(colorTree.get(m.color), [142, 114, 183]);
    });
}

// 13. The tokens of a square, whose first ones can be missing
function writeLevels(out, chances, first, context, levels) {
    let afterZero = false;
    for (let n = 0; n < 16 - first; n++) {
        const chance = chances[bands[first + n]][context];
        if (n === levels.length) {
            if (afterZero) throw new Error("There is no way to write zeros in front of an end.");
            return out.path(tokenTree.get("end"), chance);
        }
        const size = Math.abs(levels[n]), token = tokenOf(size);
        out.path(tokenTree.get(token).slice(afterZero ? 1 : 0), chance);
        out.bits(size - token, extraBits.get(token));
        if (size) out.bool(levels[n] < 0);
        afterZero = !size;
        context = Math.min(size, 2);
    }
}

// The levels of all macroblocks, each row into the next partition
function writeTokens(outs, chances, f) {
    // Does the last square in each column (row) have levels? 4 of Y, 2 of U, 2 of V, and Y2
    const above = many(columns(f), () => Array(9).fill(0));
    let left;
    f.macroblocks.forEach((m, i) => {
        const column = i % columns(f), out = outs[Math.floor(i / columns(f)) % outs.length], up = above[column], second = m.mode !== "small";
        if (!column) left = Array(9).fill(0);
        if (f.skip !== null && m.skip) return [up, left].forEach(near => near.fill(0, 0, second ? 9 : 8));
        const square = (kind, first, x, y, levels) => {
            writeLevels(out, chances[kind], first, up[x] + left[y], levels);
            up[x] = left[y] = Number(levels.length > 0);
        };
        if (second) square(1, 0, 8, 8, m.levels[0]);
        for (let k = 0; k < 16; k++) square(second ? 0 : 3, Number(second), k % 4, k >> 2, m.levels[1 + k]);
        for (let k = 0; k < 8; k++) square(2, 0, 4 + (k >> 2) * 2 + k % 2, 4 + (k >> 2) * 2 + (k >> 1) % 2, m.levels[17 + k]);
    });
}

const little = (value, bytes) => Buffer.from(many(bytes, i => value >>> 8 * i & 255));

// 9.1. The bytes in front of the first partition
export function writePlain(f, size, { shown = 1, inter = 0, start = [0x9d, 1, 0x2a] } = {}) {
    return Buffer.concat([little(inter | f.version << 1 | shown << 4 | size << 5, 3), Buffer.from(start), ...[f.w, f.h].map((side, i) => little(side | f.scales[i] << 14, 2))]);
}

// The first partition, and those with levels
export function writePartitions(f) {
    const first = new Bools(), outs = many(1 << f.partitions, () => new Bools()), chances = writeHeader(first, f);
    writeModes(first, f);
    writeTokens(outs, chances, f);
    return [first.data(), outs.map(out => out.data())];
}

export const join = (f, first, others, plain) =>
    Buffer.concat([writePlain(f, first.length, plain), first, ...others.slice(0, -1).map(part => little(part.length, 3)), ...others]);
export const write = f => join(f, ...writePartitions(f));

// The simplest WebP file with these data
export const webp = data => chunk("RIFF", Buffer.concat([Buffer.from("WEBP"), chunk("VP8 ", data)]));

/* ---- Random frames ---- */

const share = () => (some(2 ** 32) + 0.5) / 2 ** 32;            // between 0 and 1
const maybe = (percent, make) => often(percent) ? make() : null;
const around = most => between(-most, most);

// 14.1. The steps of a segment for Y, Y2 and colors, each with the one for the mean first
export function stepsOf(f, segment) {
    const clamp = place => Math.min(127, Math.max(0, place)), { quantizer: [start, ...deltas], segments: s } = f;
    const change = s?.data ? s.quantizer[segment] ?? 0 : 0, base = s?.data && s.absolute ? change : start + change;
    const [y, y2, y2Waves, color, colorWaves] = deltas.map(delta => clamp(base + (delta ?? 0)));
    return [[meanSteps[y], waveSteps[clamp(base)]], [2 * meanSteps[y2], Math.max(8, Math.floor(waveSteps[y2Waves] * 155 / 100))],
        [Math.min(132, meanSteps[color]), waveSteps[colorWaves]]];
}

// Levels in the zigzag order for strengths of about this size, but no larger than `most`
export function randomSquare(first, [mean, waves], size, most = 2000) {
    const count = often(30) ? 0 : Math.min(16, 1 + Math.floor(Math.log(share()) / Math.log(1 - one([0.1, 0.3, 0.6])))), levels = [];
    for (let place = first; place < count; place++) {
        const step = place ? waves : mean, limit = Math.min(2114, Math.floor(most / step)), side = share() - 0.5;
        const level = often(70) ? Math.round(-size / (1 + place) * Math.sign(side) * Math.log(1 - 2 * Math.abs(side)) / step) : 0;
        levels.push(Math.max(-limit, Math.min(limit, level)) + 0);          // without a negative zero
    }
    while (levels.at(-1) === 0) levels.pop();
    return levels;
}

function randomMacroblock(f, size, kinds) {
    const segment = f.segments?.chances ? some(4) : 0, mode = one(kinds), skip = f.skip !== null && often(30);
    const [first, second, color] = stepsOf(f, segment), empty = skip || often(10);
    return {
        segment, mode, small: mode === "small" ? many(16, () => one(smallModes)) : null, color: one(modes), skip,
        levels: many(25, i => empty ? [] : i ? randomSquare(i > 16 || mode === "small" ? 0 : 1, i > 16 ? color : first, size) : randomSquare(0, second, 4 * size)),
    };
}

// The same frame with random macroblocks
export const filled = (f, size = 30, kinds = ["small", ...modes]) => ({ ...f, macroblocks: many(columns(f) * rows(f), () => randomMacroblock(f, size, kinds)) });
export const someSize = () => one([5, 20, 80, 400]);

// A frame that uses everything which the format has
export function randomFrame(sizes = [1, 2, 7, 15, 16, 17, 31, 32, 33, 47, 48]) {
    // More rows of macroblocks than partitions
    const [w, h] = often(10) ? [1 + some(20), 128 + some(32)] : [one(sizes), one(sizes)];
    const f = frame(w, h, {
        version: some(4), scales: [some(4), some(4)], colorSpace: Number(often(5)), clamping: Number(often(5)), simple: some(2), sharpness: maybe(50, () => some(8)) ?? 0,
        level: maybe(80, () => some(64)) ?? 0, partitions: some(4), refresh: some(2), quantizer: [some(one([10, 60, 128])), ...many(5, () => maybe(30, () => around(15)))],
        deltas: maybe(50, () => maybe(80, () => many(8, () => maybe(50, () => around(63)))) ?? []), skip: maybe(60, () => some(256)),
    });
    if (often(50)) {
        // Together with the number of the frame, they are from 0 to `most`. Others are in `rareFrame`.
        const absolute = often(50), changes = (most, base) => many(4, () => maybe(70, () => some(most + 1) - (absolute ? 0 : base)));
        f.segments = segments({ chances: maybe(80, () => many(3, () => maybe(70, () => some(256)))), absolute, quantizer: changes(127, f.quantizer[0]), level: changes(63, f.level) });
    }
    if (often(40)) f.updates = new Map(many(some(200), () => [some(4 * 8 * 3 * 11), some(256)]));
    return filled(f, someSize(), one([["small"], ["small", ...modes], modes]));
}

// A frame with any numbers for segments and the filter, or with segments that have none
export function rareFrame() {
    const f = randomFrame(), numbers = (most, count) => many(count, () => maybe(70, () => around(most)));
    f.segments = segments({ chances: many(3, () => some(256)), data: some(3) > 0, absolute: often(50), quantizer: numbers(127, 4), level: numbers(63, 4) });
    return filled({ ...f, level: some(64), deltas: numbers(63, 8), quantizer: [some(128), ...numbers(15, 5)] }, someSize());
}

// A macroblock with levels in two squares that lead to numbers of about 16 bits
export function strongFrame() {
    const f = filled(frame(16, 16, { quantizer: [127, null, null, null, null, null] })), [m] = f.macroblocks, [first, , color] = stepsOf(f, 0), i = between(1, 24);
    for (const place of [i, (i + some(23)) % 24 + 1]) m.levels[place] = randomSquare(Number(place <= 16 && m.mode !== "small"), place > 16 ? color : first, 40000, 30000);
    return f;
}
