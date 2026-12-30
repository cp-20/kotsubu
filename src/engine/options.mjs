// The options with a few values, by their names. The first value is the default, and native/options.h has all of them in
// the same order. So a new name only needs a change here and in index.d.mts.
export const choices = {
    effort: ["balanced", "fast", "small"],
    colors: ["auto", "simple", "fine"],
    lossless: ["auto", true, false],
};

/** The place of an option's value in `choices`, from the number of all */
export const optionIn = (all, name) => all >> 4 + 2 * Object.keys(choices).indexOf(name) & 3;

// Exact pixels are a promise, so formats refuse the values that they can't keep or that make no sense there. Only WebP has
// all of them. For AVIF, quality 100 is the way to exact pixels. The other options are wishes, which all formats take.
const exact = { webp: choices.lossless, png: ["auto", true] };
export const fits = (format, lossless = "auto") => (exact[format] ?? ["auto"]).includes(lossless);

/** For quality "auto": nearly all pictures of any kind look good with these qualities, which is 71 points of SSIMULACRA2 or more. A still
    WebP or AVIF file gets a lower one if it doesn't need as much. This bit tells the C functions so. native/look.h has the goal. */
export const enough = { webp: 80, jpeg: 75, "baseline-jpeg": 75, avif: 69 }, look = 1 << 10;

// One number for all of them, which the C functions take together with the format. It's 0 without any options.
export function chosen(values) {
    let all = 0, shift = 4;
    for (const name in choices) {
        const value = values[name];
        if (value !== undefined) {
            const i = choices[name].indexOf(value);
            if (i < 0) return -1;
            all |= i << shift;
        }
        shift += 2;
    }
    return all;
}
