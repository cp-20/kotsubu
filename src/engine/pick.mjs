// What `format: "auto"` means for a conversion
import { enough, look } from "./options.mjs";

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
    // Some browsers only show the first frame of an AVIF animation. The writer for PNG needs the one for WebP to make animations.
    const moving = can("webp") ? "webp" : can("png") && writes.has("webp") ? "png" : can("avif") ? "avif" : undefined;
    return { ...as(still ?? usual), moving: as(moving ?? still ?? usual) };
}
