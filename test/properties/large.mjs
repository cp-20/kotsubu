// Files with millions of pixels. The writers in files.mjs know more forms, but need seconds for so many pixels.
import { deflateSync } from "node:zlib";
import { chunk } from "./png.mjs";

/** Two colors in squares with this side. With `number`, each pixel also changes a little. */
export function squares(w, h, side, [a, b], number) {
    const pixels = new Uint32Array(w * h);
    for (let y = 0, i = 0, state = number | 1; y < h; y++) for (let x = 0; x < w; x++, i++) {
        const color = (x / side | 0) + (y / side | 0) & 1 ? b : a;
        pixels[i] = number === undefined ? color : color ^ (state = Math.imul(state, 48271)) >>> 24 & 7;
    }
    return pixels;
}

/** Rows with 1, 8 or 24 bits for a pixel: numbers of the two colors, or red, green and blue. `reversed` is blue first. Each row begins `before` bytes later. */
function packed(pixels, w, h, bits, first, { before = 0, line = Math.ceil(w * bits / 8), reversed }) {
    const out = Buffer.alloc((before + line) * h), [r, b] = reversed ? [16, 0] : [0, 16];
    for (let y = 0, i = 0; y < h; y++) for (let x = 0, to = y * (before + line) + before; x < w; x++, i++) {
        const p = pixels[i];
        if (bits === 24) out[to++] = p >>> r, out[to++] = p >>> 8, out[to++] = p >>> b;
        else if (p !== first) out[to + (x * bits >> 3)] |= bits === 1 ? 128 >> (x & 7) : 1;
    }
    return out;
}

/** LZW codes for the numbers 0 and 1 of a GIF file, which begins with codes of 3 bits. */
function lzw(pixels, first) {
    const table = new Int16Array(8192), bytes = Buffer.alloc(pixels.length + 16);
    let size = 3, next = 6, held = 0, count = 0, length = 0, current = pixels[0] === first ? 0 : 1;
    const put = code => { for (held |= code << count, count += size; count > 7; count -= 8, held >>>= 8) bytes[length++] = held; };
    put(4);
    for (let i = 1; i < pixels.length; i++) {
        const color = pixels[i] === first ? 0 : 1, key = current * 2 + color;
        if (table[key]) { current = table[key]; continue; }
        put(current), current = color;
        if (next === 1 << size && size < 12) size++;
        if (next < 4096) table[key] = next++;
        else put(4), table.fill(0), size = 3, next = 6;
    }
    put(current);
    if (next === 1 << size && size < 12) size++;
    put(5), bytes[length++] = held;
    return bytes.subarray(0, length);
}

/** A picture of `squares` in a file. PNG and BMP have 1, 8 or 24 bits for each pixel; only 24 can hold more than two colors. */
export function largeFile(kind, bits, w, h, pixels, colors) {
    const [first] = colors, table = colors.map(p => [p & 255, p >>> 8 & 255, p >>> 16 & 255]);
    if (kind === "png") {
        const head = Buffer.of(0, 0, 0, 0, 0, 0, 0, 0, bits === 24 ? 8 : bits, bits === 24 ? 2 : 3, 0, 0, 0);
        head.writeUInt32BE(w), head.writeUInt32BE(h, 4);
        const data = deflateSync(packed(pixels, w, h, bits, first, { before: 1 }), { level: 1 });
        return Buffer.concat([Buffer.from("\x89PNG\r\n\x1a\n", "latin1"), chunk("IHDR", head), chunk("PLTE", Buffer.from(table.flat())), chunk("IDAT", data), chunk("IEND")]);
    }
    if (kind === "bmp") {
        const line = Math.ceil(w * bits / 32) * 4, from = 54 + (bits < 24 ? 8 : 0), head = Buffer.alloc(from);
        head.write("BM");
        // The height is negative, because the first row is at the top. There are two colors in the table.
        [[2, from + line * h], [10, from], [14, 40], [18, w], [22, -h], [26, bits << 16 | 1], [34, line * h], [46, bits < 24 ? 2 : 0]].forEach(([at, v]) => head.writeInt32LE(v, at));
        if (bits < 24) table.forEach(([r, g, b], i) => head.set([b, g, r], 54 + 4 * i));
        return Buffer.concat([head, packed(pixels, w, h, bits, first, { line, reversed: true })]);
    }
    const codes = lzw(pixels, first), parts = [];
    for (let at = 0; at < codes.length; at += 255) { const part = codes.subarray(at, at + 255); parts.push(Buffer.of(part.length), part); }
    return Buffer.concat([Buffer.from("GIF89a"), Buffer.of(w, w >> 8, h, h >> 8, 0xf0, 0, 0, ...table.flat(), 44, 0, 0, 0, 0, w, w >> 8, h, h >> 8, 0, 2), ...parts, Buffer.of(0, 59)]);
}
