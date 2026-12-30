import { KotsubuError } from "../errors.mjs";

// All formats that a result can have, in the order in which accepted() names them
const formats = ["avif", "webp", "jpeg", "png", "gif", "svg", "bmp", "heic", "tiff"];
// Every browser shows these, so they count unless a header refuses them.
const common = new Set(["jpeg", "png", "gif", "svg", "bmp"]);
const typeOf = format => format === "svg" ? "image/svg+xml" : "image/" + format;

/**
 * The formats that somebody can show: those of an Accept header, or a list of them, always in the same order. Without
 * either, these are WebP and all that are common.
 *
 * A browser without AVIF also sends image/* and *\/\*, so WebP and AVIF only count if the header names them. All
 * weights above 0 are the same: they say what a browser likes, and the smallest file is better for it.
 */
export function accepted(accept) {
    if (accept === undefined || accept === null) return formats.filter(format => format === "webp" || common.has(format));
    if (Array.isArray(accept) && accept.every(format => formats.includes(format))) return formats.filter(format => accept.includes(format));
    if (typeof accept !== "string") throw new KotsubuError("INVALID_OPTIONS", "Expected an Accept header, or a list of these formats: " + formats.join(", ") + ".");
    const named = new Map();
    for (const entry of accept.toLowerCase().split(",")) {
        const [type, ...rest] = entry.split(";").map(text => text.trim());
        named.set(type, rest.every(text => !/^q\s*=\s*0(\.0*)?$/.test(text)));
    }
    return formats.filter(format => named.get(typeOf(format)) ?? common.has(format));
}
