// What `format: "auto"` means for a conversion
import { enough, look, notSmall } from "./options.mjs";

// A file with these qualities usually looks as good as a lossy WebP file with the ones in front: [WebP, AVIF, JPEG]. They are
// medians of SSIMULACRA2 for photos and screenshots, which agree. Between them, the lines are straight.
const same = [[1, 1, 1], [45, 50, 50], [60, 56, 59], [70, 60, 64], [75, 62, 67], [80, 68, 76], [85, 76, 82], [90, 82, 86], [94, 88, 89], [99, 96, 96], [100, 100, 100]];
function like(format, quality) {
    const column = format === "avif" ? 1 : format === "jpeg" || format === "simple" ? 2 : 0, i = Math.max(1, same.findIndex(row => row[0] >= quality)), a = same[i - 1], b = same[i];
    return Math.round(a[column] + (b[column] - a[column]) * (quality - a[0]) / (b[0] - a[0]));
}

/** The quality of this format that looks like `p.quality` for WebP. With quality "auto", each format has its own one that is enough. */
export const qualityFor = (format, p) => p.ways & look ? enough[format === "simple" ? "jpeg" : format === "auto" ? "webp" : format] ?? 90 : like(format, p.quality);

/**
 * The options for a still picture, and in `moving` those for an animation. `p.formats` are those that somebody can show, and `writes` those
 * that there are writers for. If they have nothing in common, they get the `usual` one.
 *
 * The format "auto" is AVIF or WebP: that depends on the picture, so the common module decides. "simple" is the
 * same for JPEG and PNG.
 */
export function pick(p, { writes, usual }) {
    const can = format => p.formats.includes(format) && writes.has(format), exact = p.lossless === true || (p.lossless !== false && p.quality === 100);
    const as = format => ({ ...p, format, quality: exact ? 100 : qualityFor(format, p) });
    // AVIF keeps exact pixels too, but its files are larger then.
    const still = exact ? ["webp", "png", "avif", "jpeg"].find(can)
        : can("avif") ? can("webp") ? "auto" : "avif"
        : can("webp") ? "webp" : can("jpeg") ? can("png") ? "simple" : "jpeg" : can("png") ? "png" : undefined;
    // Files of AVIF animations are much smaller, but up to iOS 26.2 and in macOS 15, Safari doesn't know which pixels are transparent. The writer for PNG needs the one for WebP to
    // make animations.
    const other = can("webp") ? "webp" : can("png") && writes.has("webp") ? "png" : undefined;
    const moving = other && can("avif") && !exact ? { ...as("avif"), instead: as(other) } : as(other ?? (can("avif") ? "avif" : still ?? usual));
    return { ...as(still ?? usual), moving };
}

// What an animation takes: some milliseconds, and more for each 100,000 bytes of the source, and for each million pixels of all frames of the
// result. The numbers are for Node.js on an AMD EPYC 9V74. They are rough, because it matters most how much of the picture changes. As
// for a still picture in native/format-choice.c, 10 ms on Cloudflare are 5 here. Of 81 public animations with this choice, 23 stay WebP for this
// reason. 20 of them need it, and 6 others would.
const prices = { gif: { webp: [1.1, 2, 0.06], avif: [0.5, 6.3, 0.9] }, other: { webp: [0, 0.9, 6.7], avif: [0, 4.5, 15] } };
// Milliseconds, for the usual limit
const enoughTime = 5;
// With so few pixels in all frames, a WebP file is smaller.
export const fewPixels = 30000;

// Up to the usual limit, no animation with more frames becomes AVIF, or if its frames count together with more pixels, before or after they are
// resized. Most of them would take seconds. With more time, these numbers grow by the same factor.
const large = { frames: 1000, before: 2 ** 26, after: 2 ** 24 };

/** Whether an animation should be a WebP file and not an AVIF file, if it can be both. There is `room` for so many times the usual time. `pixels`
    are those of all frames of the result as whole pictures, and `before` and `after` what they count, see docs/api.md. */
export function staysWebp(kind, bytes, room, pixels, frames, before, after) {
    const { webp, avif } = prices[kind] ?? prices.other, time = ([all, size, area]) => all + size * bytes / 1e5 + area * pixels / 1e6;
    return pixels <= fewPixels || (time(avif) > enoughTime * room &&
        (time(webp) <= enoughTime * room || Math.max(frames / large.frames, before / large.before, after / large.after) > Math.max(1, room)));
}

/** The options for an AVIF animation whose frames count so many pixels together. From 2^28 before or 2^26 after resizing on, effort "small" is the
    usual one: with twice as many, it could take 17 s on an EPYC 9V74, and Cloudflare allows 30, which is about 15 there. */
export const movieWays = (ways, before, after) => before > 2 ** 28 || after > 2 ** 26 ? notSmall(ways) : ways;
