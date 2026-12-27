// TIFF 6.0 files with combinations that the usual writers don't offer.
import { deflateSync } from "node:zlib";
import { many, parts } from "../sources.mjs";
import { bytes, fixedFile, fixedPicture, segment } from "./jpeg.mjs";

// The directory follows the strips or tiles, then the long lists of values.
export function tiff(chunks, tags, big, prefix = Buffer.alloc(0), suffix = Buffer.alloc(0)) {
    const order = big ? "BE" : "LE", short = (p, n, i) => p[`writeUInt16${order}`](n, i), long = (p, n, i) => p[`writeUInt32${order}`](n, i);
    let next = 8 + prefix.length;
    const places = chunks.map(data => { const at = next; next += data.length; return at; }), sizes = chunks.map(data => data.length);
    const grid = tags[322] ? { 324: places, 325: sizes } : { 273: places, 279: sizes };
    next += suffix.length;
    const fields = Object.entries({ 282: [72, 1], 283: [72, 1], 296: 2, ...tags, ...grid });
    const head = Buffer.alloc(8), table = Buffer.alloc(6 + 12 * fields.length), more = [];
    head.write(big ? "MM" : "II");
    short(head, 42, 2);
    const pad = Buffer.alloc(next % 2);
    next += pad.length;
    long(head, next, 4);
    next += table.length;
    short(table, fields.length, 0);
    fields.forEach(([key, value], i) => {
        const tag = +key, at = 2 + 12 * i, values = [value].flat();
        const small = tag === 336 && big && values.every(v => v <= 255);
        const type = [282, 283, 318, 529, 532].includes(tag) ? 5 : [273, 278, 279, 292, 293, 324, 325, 513, 514, 520].includes(tag) ? 4 : small ? 1 : 3;
        const size = type === 3 ? 2 : 4, data = type === 1 ? Buffer.from(values) : Buffer.alloc(size * values.length);
        if (type !== 1) values.forEach((v, j) => (size === 2 ? short : long)(data, v, j * size));
        short(table, tag, at);
        short(table, type, at + 2);
        long(table, values.length / (type === 5 ? 2 : 1), at + 4);
        if (data.length <= 4) data.copy(table, at + 8);
        else {
            long(table, next, at + 8);
            more.push(data);
            next += data.length;
        }
    });
    return Buffer.concat([head, prefix, ...chunks, suffix, pad, table, ...more]);
}

// Section 22, JPEGProc 14. Each difference with k significant bits has k ones and a zero before it.
// With the complete stream the strip starts after SOS. Without it, the tables are separate and
// each strip begins a new restart interval (T.81 H.1.1). So does each tile, which has all of its pixels (section 15).
export function oldLossless({ some, between }, n, predictor, shift, complete, tiled = false) {
    const w = between(6, 27), h = between(8, 23), big = some(2), orientation = between(1, 8), rows = between(1, 5);
    const names = n === 1 ? [1] : [82, 71, 66], repeat = v => names.map(() => v), tileW = 16 * between(1, 2), line = tiled ? Math.ceil(w / tileW) * tileW : w;
    const values = many(line * 32 * n, i => i ? some(256 >> shift) : 0); // With no shift the first byte needs stuffing.
    const scan = (left, top, w, h) => {
        let bits = "";
        for (let i = 0; i < w * h * n; i++) {
            const x = Math.floor(i / n) % w, y = Math.floor(i / n / w), at = ((top + y) * line + left + x) * n + i % n;
            const a = values[at - n], b = values[at - n * line], c = values[at - n * line - n];
            const expected = !y ? x ? a : 128 >> shift : !x ? b :
                [0, a, b, c, a + b - c, a + ((b - c) >> 1), b + ((a - c) >> 1), (a + b) >> 1][predictor];
            const d = values[at] - expected, k = 32 - Math.clz32(Math.abs(d));
            bits += "1".repeat(k) + "0" + (k ? (d < 0 ? d + (1 << k) - 1 : d).toString(2).padStart(k, "0") : "");
        }
        return Buffer.from(many(Math.ceil(bits.length / 8), i => parseInt(bits.slice(i * 8, i * 8 + 8).padEnd(8, "1"), 2))
            .flatMap(v => v === 255 ? [v, 0] : [v]));
    };
    const strips = many(Math.ceil(h / rows), i => scan(0, i * rows, w, Math.min(rows, h - i * rows)));
    const table = bytes(many(16, i => +(i < 10)), many(10, i => i)), interval = rows * w;
    const head = bytes(255, 216, segment(196, 0, table), segment(195, 8, 0, h, 0, w, n, names.flatMap(id => [id, 17, 0])),
        segment(221, interval >> 8, interval & 255), segment(218, n, names.flatMap(id => [id, 0]), predictor, 0, shift));
    const all = bytes(strips.flatMap((s, i) => i ? [255, 208 + (i - 1) % 8, s] : [s])), tail = bytes(255, 217), jpeg = bytes(head, all, tail);
    const tags = { 256: w, 257: h, 258: repeat(8), 262: n === 1 ? 1 : 2, 274: orientation, 277: n, 278: h, 284: 1 };
    const old = { ...tags, 259: 6, 512: 14, 515: interval, 517: repeat(predictor), ...shift && { 518: repeat(shift) }, 520: repeat(complete ? 15 : 8) };
    // There can be more restarts inside of each tile.
    const each = [1, 2, 8, 16][some(4)], tiles = tiled && many(Math.ceil(h / 16) * line / tileW, i => bytes(many(16 / each, k =>
        [...k ? [255, 208 + (k - 1) % 8] : [], scan(i * tileW % line, Math.floor(i * tileW / line) * 16 + k * each, tileW, each)]).flat()));
    const file = complete ? tiff([all], { ...old, 513: 8, 514: jpeg.length }, big, head, tail) :
        tiled ? tiff(tiles, { ...old, 278: h, 322: tileW, 323: 16, 515: tileW * each }, big, table) : tiff(strips, { ...old, 278: rows }, big, table);
    const known = many(w * h, i => [...[0, 1, 2].map(j => values[n * (Math.floor(i / w) * line + i % w) + (n === 1 ? 0 : j)] << shift), 255]);
    return { file, modern: tiff([jpeg], { ...tags, 259: 7 }, big), w, h, known, orientation, format: "tiff",
        kind: `old lossless JPEG, ${w} × ${h} with ${n} channels, predictor ${predictor}, shift ${shift}, complete ${complete}, ${tiled ? `tiles with ${tileW} columns` : "strips"}` };
}

// TIFF 6.0 section 11 and table 4 of T.4. Each strip has a pair of identical rows.
// The first changes coding within a row. The second can copy the previous one with vertical steps.
export function fax({ between, some }, mode, reversed, orientation) {
    const group4 = mode === 4, mixed = mode === 2, w = between(36, 109), h = 12, big = some(2), gray = some(2);
    const eol = "000000000001", start = group4 ? "" : eol + (mixed ? "1" : ""), again = group4 ? "" : eol + (mixed ? "0" : "");
    const pack = (s, reverse) => Buffer.from(many(Math.ceil(s.length / 8), i => {
        const word = s.slice(8 * i, 8 * i + 8).padEnd(8, "0");
        return parseInt(reverse ? [...word].reverse().join("") : word, 2);
    }));
    const raw = (s, tag, two) => (two ? "0000001111" : "000000001111") + s.replaceAll("00000", "000001") + "0000001" + tag;
    const strips = [], plain = [], known = [];
    for (let i = 0; i < h / 2; i++) {
        const before = i % 2 ? "00011" : "", after = i % 3 === 0 ? "" : i % 3 === 1 ? "000011111" : "111110000";
        const length = w - before.length - after.length, end = "1" + "0".repeat(i + 4);
        const middle = many(length - end.length, () => some(2)).join("") + end, row = before + middle + after;
        const horizontal = group4 ? "001" : "";
        let data = start + (before ? horizontal + "100011" : "") + raw(middle, after[0] ?? "1", group4);
        if (after) data += horizontal + (after[0] === "0" ? "10110011" : "00111011");
        data += again;
        if (group4 || mixed) {
            const at = i % 2 ? between(1, w - 2) : 0;
            if (at) data += raw(row.slice(0, at), row[at], true);
            const transitions = [...row].filter((v, j) => j >= at + (at ? 1 : 0) && v !== (row[j - 1] ?? "0")).length;
            data += "1".repeat(transitions + 1);
        } else data += raw(row, row.endsWith("1") ? "0" : "1", false);
        strips.push(pack(data + (group4 ? eol + eol : ""), reversed));
        plain.push(Buffer.concat([pack(row), pack(row)]));
        for (const v of row + row) known.push([...Array(3).fill(+v === gray ? 255 : 0), 255]);
    }
    const tags = { 256: w, 257: h, 258: 1, 262: gray, 274: orientation, 277: 1, 278: 2 };
    const file = tiff(strips, { ...tags, 259: group4 ? 4 : 3, 266: reversed ? 2 : 1, [group4 ? 293 : 292]: mixed ? 3 : 2 }, big);
    return { file, plain: tiff(plain, { ...tags, 259: 1 }, big), w, h, known, orientation, format: "tiff",
        kind: `fax with uncompressed runs, mode ${mode}, reversed ${reversed}` };
}

// Single bytes as nine-bit LZW codes. Clear the table before the codes get longer.
function lzw(data) {
    const codes = [...parts(Array.from(data), 200).flatMap(bytes => [256, ...bytes]), 257];
    const out = Buffer.alloc(Math.ceil(9 * codes.length / 8));
    codes.forEach((code, i) => {
        const at = i * 9 >> 3;
        out[at] |= code >> (1 + i % 8);
        out[at + 1] |= code << (7 - i % 8);
    });
    return out;
}

// Section 14: subtract the preceding sample of the same color before packing a row.
export function predicted({ some, between }, bits, tiled) {
    const w = between(1, 63), h = between(1, 35), width = tiled ? 16 : w, rows = tiled ? 16 : between(1, h);
    const mask = (1 << bits) - 1, values = many(w * h, () => some(mask + 1)), blackIsZero = some(2), big = some(2);
    const known = values.map(v => [...Array(3).fill((blackIsZero ? v : mask - v) * 255 / mask), 255]);
    const tags = { 256: w, 257: h, 258: bits, 259: 5, 262: blackIsZero, 277: 1, ...tiled ? { 322: width, 323: rows } : { 278: rows } };
    const file = predict => {
        const all = [];
        for (let y = 0; y < h; y += rows) for (let x = 0; x < w; x += width) {
            const n = tiled ? rows : Math.min(h - y, rows), stride = Math.ceil(width * bits / 8), data = Buffer.alloc(n * stride);
            for (let j = 0; j < n; j++) for (let i = 0; i < width; i++) {
                if (x + i >= w || y + j >= h) continue;
                const at = (y + j) * w + x + i, v = values[at] - (predict && i ? values[at - 1] : 0);
                data[j * stride + (i * bits >> 3)] |= (v & mask) << (8 - bits - i * bits % 8);
            }
            all.push(lzw(data));
        }
        return tiff(all, { ...tags, 317: predict ? 2 : 1 }, big);
    };
    return { file: file(true), plain: file(false), known, w, h, format: "tiff", kind: `${bits} bits with horizontal differences in ${tiled ? "tiles" : "strips"}` };
}

// Section 2 gives the directory a two-byte count. Private tags needn't describe the pixels.
export function privateTags({ between, noise }, big, count) {
    const w = between(2, 15), h = between(2, 8), gray = noise(w * h);
    const tags = { 256: w, 257: h, 258: 8, 259: 1, 262: 1, 277: 1, 278: h };
    for (let i = 0; i < count; i++) tags[0xd000 + i] = i;
    const known = Array.from(gray, v => [v, v, v, 255]);
    return { file: tiff([gray], tags, big), known, w, h, format: "tiff", kind: `${count} private tags` };
}

// Even a palette whose largest value fits in a byte has 16 bits per channel (section 8).
export function palette({ some }, bits, big, high) {
    const w = 16, h = 16, count = 1 << bits, values = many(w * h, i => i % count);
    const colors = many(3 * count, i => i ? some(high + 1) : high);
    const data = Buffer.from(bits === 8 ? values : parts(values, 2).map(([a, b]) => a << 4 | b));
    const file = tiff([data], { 256: w, 257: h, 258: bits, 259: 1, 262: 3, 277: 1, 278: h, 320: colors }, big);
    const known = values.map(v => [...many(3, i => colors[i * count + v] / 257), 255]);
    return { file, known, w, h, format: "tiff", kind: `${count} colors up to ${high}` };
}

// Floating point for a number from 0 to 65535
function real(big, v) {
    const data = Buffer.alloc(4);
    data[big ? "writeFloatBE" : "writeFloatLE"](v / 65535);
    return data;
}

// Technical note 3: the nearest number with 5 bits for the exponent and 10 for the fraction
function half(v) {
    const size = Math.abs(v), exponent = Math.max(-14, Math.floor(Math.log2(size)));
    // One that is rounded up to the next power of two gets the next exponent by itself.
    return (v < 0 ? 0x8000 : 0) + (exponent + 14) * 1024 + Math.round(size * 2 ** (10 - exponent));
}

// Four constant 8 × 8 squares. With one DC level per square JPEG can reproduce every sample exactly.
function squares(values, tags, jpeg, big, bits = 8, planar = false) {
    const w = 16, h = 16, channels = values[0].length;
    const pixels = many(w * h, i => values[2 * (i >> 7) + (i >> 3 & 1)]);
    const fields = { 256: w, 257: h, 258: Array(channels).fill(bits), 259: jpeg ? 7 : 1, 277: channels, 278: h, 284: planar ? 2 : 1, ...tags };
    const strips = [];
    if (jpeg) {
        const source = fixedPicture(Array(channels).fill([1, 1]), { w, h });
        for (const table of source.steps) table.fill(1);
        source.picture.parts.forEach((part, k) => {
            part.levels = values.map(pixel => [8 * (pixel[k] - 128), ...Array(63).fill(0)]);
        });
        strips.push(fixedFile(source, 0, [[[...source.picture.parts.keys()], 0, 63, 0, 0]]));
    } else for (let plane = 0; plane < (planar ? channels : 1); plane++) {
        const all = planar ? pixels.map(p => p[plane]) : pixels.flat();
        if (bits === 32) strips.push(Buffer.concat(all.map(v => real(big, v))));
        else if (bits === 16) strips.push(Buffer.from(all.flatMap(v => big ? [v >> 8, v] : [v, v >> 8])));
        else strips.push(Buffer.from(all));
    }
    return { file: tiff(strips, fields, big), pixels, w, h, format: "tiff" };
}

// Section 21: the coefficients and coding range in the directory apply equally to JPEG and plain samples.
export function ycc({ between, some }, luma, video, jpeg, values = many(4, () => [between(55, 200), between(100, 157), between(100, 157)])) {
    const sum = luma.reduce((a, b) => a + b);
    const [kr, kg, kb] = luma.map(v => v / sum), low = video ? 16 : 0, high = video ? 235 : 255, top = video ? 240 : 255;
    const tags = { 262: 6, 529: luma.flatMap(v => [v, sum]), 530: [1, 1], 532: [low, high, 128, top, 128, top].flatMap(v => [v, 1]) };
    const { pixels, ...picture } = squares(values, tags, jpeg, some(2));
    const known = pixels.map(([y, cb, cr]) => {
        const light = (y - low) * 255 / (high - low);
        const r = light + (cr - 128) * 127 / (top - 128) * (2 - 2 * kr), b = light + (cb - 128) * 127 / (top - 128) * (2 - 2 * kb);
        return [r, (light - kr * r - kb * b) / kg, b, 255].map(v => Math.max(0, Math.min(255, v)));
    });
    return { ...picture, known, kind: `YCbCr with weights ${luma}, video ${video}, JPEG ${jpeg}` };
}

// Section 23: the light of L* for a neutral color, from 0 to 1. A neutral sRGB color has the same relative luminance in each channel.
function neutral(l) {
    const y = l <= 8 ? l / 903.3 : ((l + 16) / 116) ** 3;
    return y <= 0.0031308 ? 12.92 * y : 1.055 * y ** (1 / 2.4) - 0.055;
}

// Section 23 permits just L* for monochrome images.
export function lightness({ some }, alpha, planar, jpeg) {
    const values = [[0], [255], [some(21)], [32 + some(201)]];
    if (alpha) for (const pixel of values) pixel.push(1 + some(255));
    const { pixels, ...picture } = squares(values, { 262: 8, ...alpha ? { 338: 2 } : {} }, jpeg, some(2), 8, planar);
    const known = pixels.map(([l, a = 255]) => {
        const v = neutral(l * 100 / 255);
        return [v * a, v * a, v * a, a];
    });
    return { ...picture, known, kind: `L* only, alpha ${alpha}, planar ${planar}, JPEG ${jpeg}` };
}

// The same with colors that were multiplied by the opacity of their pixels (section 18). All of their bits count.
export function fadedPalette({ some, between }, bits, planar) {
    const w = 16, h = 16, count = 1 << bits, scale = 255 / (count - 1), values = many(w * h, i => i % count), alpha = many(count, () => between(1, count - 1));
    const colors = many(3 * count, i => Math.round(some(65536) * alpha[i % count] * scale / 255)), pack = v => Buffer.from(bits === 8 ? v : parts(v, 2).map(([a, b]) => a << 4 | b));
    const planes = planar ? [values, values.map(v => alpha[v])] : [values.flatMap(v => [v, alpha[v]])];
    const file = tiff(planes.map(pack), { 256: w, 257: h, 258: [bits, bits], 259: 1, 262: 3, 277: 2, 278: h, 284: planar ? 2 : 1, 320: colors, 338: 1 }, some(2));
    const known = values.map(v => [...many(3, i => colors[i * count + v] / 257), alpha[v] * scale]);
    return { file, known, w, h, format: "tiff", kind: `${count} colors with associated opacity, planar ${planar}` };
}

// Section 18: samples of any kind can be multiplied by the opacity, and then they have to say the same as those which aren't.
// `straight` is the same picture with samples that aren't multiplied. Its colors are only known without L*a*b*.
export function opacity({ some, between }, colors, bits, associated, planar, skip, jpeg = false) {
    const high = 2 ** Math.min(bits, 16) - 1, part = [3, 5, 15][some(3)], most = high / part, half = (high - 1) / 2;
    const [photo, channels] = { white: [0, 1], black: [1, 1], rgb: [2, 3], inks: [5, 4], lab: [8, 3], lightness: [8, 1] }[colors];
    const light = i => colors === "lab" && i % channels ? between(-Math.floor(half / part), Math.floor(half / part)) : some(most + 1);
    // All products are whole numbers.
    const values = many(4, i => ({ v: many(channels, j => part * light(j)), a: i ? Math.ceil(part / 3) + some(part - Math.ceil(part / 3) + 1) : part - 1 }));
    // Where 0 is white, other programs agree that the light was multiplied, and not the darkness.
    const times = (v, a) => colors === "white" ? high - (high - v) * a / part : v * a / part;
    const samples = multiplied => values.map(({ v, a }) => [...v.map(v => (multiplied ? times(v, a) : v) & high), ...many(skip, () => some(high + 1)), a * most]);
    const fields = kind => ({ 262: photo, 338: [...Array(skip).fill(0), kind], ...bits === 32 && { 339: Array(channels + skip + 1).fill(3) } }), big = some(2);
    const { pixels, ...picture } = squares(samples(associated), fields(associated ? 1 : 2), jpeg, big, bits, planar);
    const known = pixels.map((_, i) => {
        const { v, a } = values[2 * (i >> 7) + (i >> 3 & 1)], [r, g = r, b = r, k = 0] = v.map(v => v / high), opaque = 255 * a / part;
        const rgb = { white: () => Array(3).fill(1 - r), inks: () => [r, g, b].map(ink => (1 - ink) * (1 - k)), lightness: () => Array(3).fill(neutral(100 * r)) }[colors]?.() ?? [r, g, b];
        return [...rgb.map(v => v * opaque), opaque];
    });
    return { ...picture, known, straight: squares(samples(false), fields(2), jpeg, big, bits, planar).file,
        kind: `${colors} with ${bits} bits, ${associated ? "associated" : "straight"} opacity behind ${skip} others, planar ${planar}, JPEG ${jpeg}` };
}

// Sections 20 and 21: the levels of black and white are fractions, and can be less than one sample apart.
export function closeLevels({ some, between }, bits, ycc) {
    const under = bits === 8 ? 1e7 : 65000, one = 1 << (bits - 8), middle = one * between(20, 235), before = between(1, 9), behind = between(1, 9);
    const pair = [middle * under - before, under, middle * under + behind, under];
    const values = [middle, middle - 1, middle + 1, middle].map(v => ycc ? [v, 128, 128] : [v, v, v]);
    const { pixels, ...picture } = squares(values, { 262: ycc ? 6 : 2, ...ycc && { 530: [1, 1] }, 532: ycc ? [...pair, 128, 1, 255, 1, 128, 1, 255, 1] : [...pair, ...pair, ...pair] }, false, some(2), bits);
    const known = pixels.map(([v]) => [...Array(3).fill(v < middle ? 0 : v > middle ? 255 : 255 * before / (before + behind)), 255]);
    return { ...picture, known, kind: `${ycc ? "YCbCr" : "RGB"} with ${bits} bits, black at ${pair.slice(0, 2).join("/")} and white at ${pair.slice(2).join("/")}` };
}

// Runs and literals of up to 100 bytes (section 9)
const packBits = data => Buffer.concat(parts([...data], 100).map(bytes => bytes.length > 1 && bytes.every(v => v === bytes[0]) ? Buffer.of(257 - bytes.length, bytes[0]) : Buffer.of(bytes.length - 1, ...bytes)));

const turnedBits = many(256, i => parseInt(i.toString(2).padStart(8, "0").split("").reverse().join(""), 2));

// Any row of single bits as runs of one or no pixels (T.4 and T.6). Group 4 has such pairs, too, and they end at the end of the row.
const runs = (row, end) => row.map((v, i) => (v ? "00110101010" : "000111") + (v || i === row.length - 1 && !end ? "" : "0000110111"));
const faxed = (rows, compression) => {
    const text = compression === 2 ? rows.map(row => runs(row).join("")).map(s => s.padEnd(Math.ceil(s.length / 8) * 8, "0")).join("") :
        compression === 3 ? rows.map(row => "000000000001" + runs(row).join("")).join("") : rows.map(row => runs(row, true).map(s => "001" + s).join("")).join("") + "000000000001".repeat(2);
    return Buffer.from(text.match(/.{1,8}/g).map(s => parseInt(s.padEnd(8, "0"), 2)));
};

// How rows can be in a file, and any samples with any meaning. Both have nothing to do with each other: `plain` has the same samples in
// a single strip without compression, and shows the same.
export function layout({ some, between, one, often }) {
    const [photo, channels, depths, name] = one([[0, 1, [1, 2, 4, 8, 16, 32], "white"], [1, 1, [1, 2, 4, 8, 16, 32], "black"], [2, 3, [1, 2, 4, 8, 16, 32], "rgb"], [3, 1, [1, 2, 4, 8], "palette"],
        [5, 4, [1, 2, 4, 8, 16], "inks"], [6, 3, [8], "ycc"], [8, 3, [8, 16], "lab"], [8, 1, [8], "lightness"]]), bits = one(depths), most = 2 ** bits - 1, real = bits === 32 || bits === 16 && photo < 3 && often(30);
    const extras = often(50) ? [] : many(between(1, 3), () => some(3)), n = channels + extras.length, w = between(1, 50), h = between(1, 40), ranged = often(40), float = new DataView(new ArrayBuffer(4));
    const number = () => {
        if (!real) return some(2) ? some(2 ** bits) : some(2) && most;
        const v = some(1300) / 1000 - 0.1;
        if (bits === 16) return half(v);
        float.setFloat32(0, v);
        return float.getUint32(0);
    };
    const values = many(w * h, () => many(n, number)), level = () => real ? [some(400), 999] : [some(most + 1), between(1, 3)];
    const tags = { 256: w, 257: h, 258: Array(n).fill(bits), 262: photo, 277: n, ...extras.length && { 338: extras }, ...real && { 339: Array(n).fill(3) },
        ...name === "palette" && { 320: many(3 * 2 ** bits, () => some(65536)) }, ...name === "ycc" && { 530: [1, 1] },
        ...ranged && (name === "rgb" || name === "ycc") && { 532: many(6, level).flat() }, ...ranged && name === "inks" && { 336: many(one([2, 8]), () => some(most + 1)) } };
    // A row of a strip or tile with so many samples for each pixel. The two predictors are in section 14 and technical note 3.
    const pack = (row, step, big, predictor) => {
        const v = row.map((v, i) => (predictor === 2 && i >= step ? v - row[i - step] : v) >>> 0), data = Buffer.alloc(Math.ceil(v.length * bits / 8));
        if (bits < 8) v.forEach((v, i) => { data[i * bits >> 3] |= (v & most) << (8 - bits - i * bits % 8); });
        else v.forEach((v, i) => { for (let k = 0; k < bits / 8; k++) data[i * bits / 8 + k] = v / 2 ** (8 * (big ? bits / 8 - 1 - k : k)); });
        if (predictor !== 3) return data;
        const planes = Buffer.concat(many(bits / 8, k => Buffer.from(row.map(v => v >>> bits - 8 - 8 * k))));
        return planes.map((v, i) => i >= step ? v - planes[i - step] : v);
    };
    const write = ({ tileW, rows, planar, compression, predictor, big, turned, orientation }) => {
        const all = [], width = tileW || w;
        for (const plane of planar ? many(n, k => k) : [-1]) for (let y = 0; y < h; y += rows) for (let x = 0; x < w; x += width) {
            const single = [], lines = many(tileW ? rows : Math.min(rows, h - y), j => {
                // What is outside of the picture has other samples.
                const pixels = many(width, i => x + i < w && y + j < h ? values[(y + j) * w + x + i] : Array(n).fill(most));
                const row = planar ? pixels.map(pixel => pixel[plane]) : pixels.flat();
                single.push(row);
                return pack(row, planar ? 1 : n, big, predictor);
            });
            // Each row begins with a new code of PackBits.
            const data = compression === 32773 ? Buffer.concat(lines.map(packBits)) : Buffer.concat(lines), packed = compression > 1 && compression < 5 ? faxed(single, compression) : { 5: lzw, 8: deflateSync }[compression]?.(data) ?? data;
            all.push(turned ? packed.map(v => turnedBits[v]) : packed);
        }
        return tiff(all, { ...tags, 259: compression, 274: orientation, 284: planar ? 2 : 1, 317: predictor, ...turned && { 266: 2 }, ...tileW ? { 322: tileW, 323: rows } : { 278: rows } }, big);
    };
    const planar = n > 1 && often(50), tileW = often(50) && 16 * between(1, 4), compression = one([1, 5, 8, 32773, ...bits === 1 && (planar || n === 1) ? [2, 3, 4] : []]);
    const way = { tileW, rows: tileW ? 16 * between(1, 3) : between(1, h), planar, compression, predictor: compression === 5 || compression === 8 ? one([1, 2, real ? 3 : 2]) : 1,
        big: some(2) === 1, turned: often(20), orientation: often(30) ? between(2, 8) : 1 };
    return { file: write(way), plain: write({ rows: h, compression: 1, predictor: 1, orientation: 1 }), w, h, orientation: way.orientation, format: "tiff",
        kind: `${name} with ${bits} bits${real ? " of floating point" : ""}, extra samples ${extras}, tags ${Object.keys(tags)}, ${JSON.stringify(way)}` };
}

// Section 21: the two chrominance planes have fewer rows or columns, but as many strips or tiles as Y.
export function yccPlanes({ between, some, noise }, across, down, tiled, compressed, orientation) {
    const w = across * between(9, 18), h = down * between(6, 19), width = tiled ? 16 : w, rows = tiled ? 16 : down * between(1, 5);
    const predicted = compressed && orientation > 4;
    const planes = [noise(w * h), noise(w * h / (across * down)), noise(w * h / (across * down))], strips = [];
    for (const [i, plane] of planes.entries()) {
        const dx = i ? across : 1, dy = i ? down : 1;
        for (let y = 0; y < h; y += rows) for (let x = 0; x < w; x += width) {
            const span = width / dx, lines = (tiled ? rows : Math.min(rows, h - y)) / dy, data = Buffer.alloc(span * lines);
            for (let row = 0; row < lines && y + row * dy < h; row++) {
                const at = (y / dy + row) * (w / dx) + x / dx;
                plane.copy(data, row * span, at, at + Math.min(width, w - x) / dx);
                if (predicted) for (let j = (row + 1) * span - 1; j > row * span; j--) data[j] -= data[j - 1];
            }
            strips.push(compressed ? lzw(data) : data);
        }
    }
    const tags = { 256: w, 257: h, 258: [8, 8, 8], 259: compressed ? 5 : 1, 262: 6, 274: orientation, 277: 3, 284: 2,
        ...tiled ? { 322: width, 323: rows } : { 278: rows }, ...predicted ? { 317: 2 } : {},
        530: [across, down], 532: [0, 255, 128, 255, 128, 255].flatMap(v => [v, 1]) };
    return { file: tiff(strips, tags, some(2)), w, h, orientation, planes: Buffer.concat(planes), format: "tiff",
        kind: `YCbCr planes, ${across} × ${down}, ${tiled ? "tiles" : "strips"}, LZW ${compressed}` };
}

// Inks have 0% and 100% endpoints (section 16). RGB has a black and white code for each channel (section 20).
export function ranges({ between, some }, ink, bits, separate, jpeg, planar) {
    const count = ink ? 4 : 3, endpoints = separate === null ? [0, 65535] : bits === 16 ? [24576, 24612] : ink ? [64, 214] : [16, 235];
    const pairs = many(count, j => separate ? [endpoints[0] + j, endpoints[1] - j] : endpoints);
    if (ink && separate) pairs[2].reverse();
    const tags = ink ? { 262: 5, 332: 1, ...separate !== null && { 336: separate ? pairs.flat() : endpoints } } :
        { 262: 2, 532: pairs.flat().flatMap(v => [v, 1]) };
    const values = many(4, i => pairs.map(([low, high]) => i === 0 ? low : i === 1 ? high : between(Math.min(low, high), Math.max(low, high))));
    const { pixels, ...picture } = squares(values, tags, jpeg, some(2), bits, planar);
    const known = pixels.map(samples => {
        const levels = pairs.map(([low, high], j) => (samples[j] - low) / (high - low));
        return [...levels.slice(0, 3).map(v => 255 * (ink ? (1 - v) * (1 - levels[3]) : v)), 255];
    });
    return { ...picture, known, kind: `${ink ? "DotRange" : "ReferenceBlackWhite"} ${pairs}, ${bits} bits, JPEG ${jpeg}, planar ${planar}` };
}

// Section 8: each extra sample has its own meaning. An opacity can follow an unused sample.
export function extra({ some, between }, colors, planar, bits, orientation, skip) {
    const w = between(1, 41), h = between(2, 22), rows = between(1, h - 1), count = 1 << bits, mask = count - 1;
    const channels = colors === 2 ? 3 : 1, extras = [...Array(skip).fill(0), 2, ...Array(some(2)).fill(0)], samples = channels + extras.length;
    const values = many(w * h, () => many(samples, () => some(count))), map = many(count * 3, () => some(256));
    const scale = v => v * 255 / mask, known = values.map(v => {
        const alpha = scale(v[channels + skip]);
        const rgb = colors === 3 ? many(3, i => map[i * count + v[0]]) : colors === 2 ? v.slice(0, 3) : Array(3).fill(scale(v[0]));
        return [...rgb.map(c => c * alpha / 255), alpha];
    });
    const tags = { 256: w, 257: h, 258: Array(samples).fill(bits), 259: 1, 262: colors, 274: orientation, 277: samples, 278: rows,
        284: planar ? 2 : 1, ...colors === 3 ? { 320: map.map(v => v * 257) } : {}, 338: extras };
    const strips = many(planar ? samples : 1, plane => parts(parts(values, w), rows).map(strip => Buffer.concat(strip.map(row => {
        const data = row.flatMap(pixel => planar ? [pixel[plane]] : pixel), bytes = Buffer.alloc(Math.ceil(data.length * bits / 8));
        data.forEach((v, i) => { bytes[i * bits >> 3] |= v << (8 - bits - i * bits % 8); });
        return bytes;
    })))).flat();
    return { file: tiff(strips, tags, some(2)), known, w, h, orientation, format: "tiff", kind: `color ${colors}, ${bits} bits, extras ${extras}, separate ${planar}` };
}
