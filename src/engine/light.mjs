// Whether a conversion is short enough for the thread that answers requests. Nobody can measure this before, and Workers have no clock.
// The prices are those of native/format-choice.c: milliseconds on an AMD EPYC 9V74, and more for each 100,000 bytes and each million pixels of the source
// and of the result. Cloudflare takes about twice as long, so 3 are 6 ms of the 10 there. Of 1,649 public pictures, 2 of the 203 below it needed more than 10.
const prices = {
    0xff: { webp: [0.9, 0.38, 0.12, 15], avif: [1.1, 0.39, 0.1, 28.5] },
    0x89: { webp: [1.2, 0.84, 0.5, 7.5], avif: [1.4, 0.79, 0.59, 20.5] },
    0x52: { webp: [1.6, 5.3, 0.5, 6.7], avif: [2, 4.7, 1.1, 21.5] },
};
const enough = 3;
// The first frame of a GIF file is like a PNG file, but takes so much more for each million pixels. With two widths for each of 55 public files, 51 results are below
// `enough`, and one of them took more than 5 ms. Nobody knows how much of a file this frame is, so all of it counts.
const drawing = 1.2;
/** A larger file is never light, so nobody has to read it for that. */
export const LIGHT_BYTES = 256 << 10;

/** The width and height that the header of a JPEG, PNG or WebP file names, or that of a GIF file. An animation only has them if somebody wants its `first` frame. */
function sides(b, first) {
    const big = i => b[i] << 8 | b[i + 1];
    if (b[0] === 0x89) return b.length > 24 ? [big(16) * 65536 + big(18), big(20) * 65536 + big(22)] : undefined;
    if (b[0] === 0x47) return first && b.length > 13 ? [b[7] << 8 | b[6], b[9] << 8 | b[8]] : undefined;
    if (b[0] === 0xff) for (let i = 2; i + 9 <= b.length && b[i] === 0xff;) {
        const marker = b[i + 1];
        if (marker === 0xff) i++;
        else if (marker >= 0xc0 && marker <= 0xcf && ![0xc4, 0xc8, 0xcc].includes(marker)) return [big(i + 7), big(i + 5)];
        else i += 2 + big(i + 2);
    }
    if (b[0] === 0x52 && b.length > 30) switch (b[15]) {
        case 0x4c: return [((b[22] & 63) << 8 | b[21]) + 1, ((b[24] & 15) << 10 | b[23] << 2 | b[22] >> 6) + 1];
        case 0x20: return [(b[27] & 63) << 8 | b[26], (b[29] & 63) << 8 | b[28]];
        case 0x58: return b[20] & 2 && !first ? undefined : [(b[26] << 16 | b[25] << 8 | b[24]) + 1, (b[29] << 16 | b[28] << 8 | b[27]) + 1];
    }
}

export function light(bytes, { width = Infinity, height = Infinity, dpr = 1, fit, format = "webp", accept, quality = "auto", effort = "balanced", lossless, frame }) {
    const gif = bytes[0] === 0x47, price = prices[gif ? 0x89 : bytes[0]], size = price && bytes.length <= LIGHT_BYTES && sides(bytes, frame === 0);
    // Nobody has measured the others.
    if (!size || quality !== "auto" || effort === "small" || lossless || format === "png" || frame) return false;
    const [w, h] = size, across = Math.min(1, width * dpr / w), down = Math.min(1, height * dpr / h), scale = Math.min(across, down), [all, file, source, result] = price[format === "avif" || accept?.includes("avif") ? "avif" : "webp"];
    return all + file * bytes.length / 1e5 + ((source + (gif ? drawing : 0)) * w * h + result * w * h * (fit === "cover" ? across * down : scale * scale)) / 1e6 <= enough;
}
