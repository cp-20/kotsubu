// TIFF 6.0 files with combinations that the usual writers don't offer.
import { many, parts } from "../sources.mjs";

// The strips or tiles start at byte 8. The directory follows them, then the long lists of values.
export function tiff(chunks, tags, big) {
    const order = big ? "BE" : "LE", short = (p, n, i) => p[`writeUInt16${order}`](n, i), long = (p, n, i) => p[`writeUInt32${order}`](n, i);
    let next = 8;
    const places = chunks.map(data => { const at = next; next += data.length; return at; }), sizes = chunks.map(data => data.length);
    const grid = tags[322] ? { 324: places, 325: sizes } : { 273: places, 279: sizes };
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
        const type = [282, 283, 318, 529, 532].includes(tag) ? 5 : [273, 278, 279, 324, 325].includes(tag) ? 4 : 3;
        const size = type === 3 ? 2 : 4, data = Buffer.alloc(size * values.length);
        values.forEach((v, j) => (size === 2 ? short : long)(data, v, j * size));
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
    return Buffer.concat([head, ...chunks, pad, table, ...more]);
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
