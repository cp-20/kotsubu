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

/** The same options, but with effort "balanced" instead of "small" */
export const notSmall = all => (all >> 4 & 3) === choices.effort.indexOf("small") ? all & ~(3 << 4) : all;

/** For quality "auto": nearly all pictures of any kind look good with these qualities, which is 71 points of SSIMULACRA2 or more. A
    picture gets what it needs instead, which can also be a bit more. This bit tells the C functions so. native/look.h has the goal. */
export const enough = { webp: 80, jpeg: 75, "baseline-jpeg": 75, avif: 69 }, look = 1 << 10;

// The time that a conversion should take on Cloudflare, in tenths of a ms, stands above all others. 0 is the usual limit of a free Worker.
// All limits for the time, here and in the C functions, are so many times those for 10 ms. See native/took.h.
const place = 11, unlimited = (1 << 20) - 1;
/** How many times the usual limit there is, from the number of all options */
export const room = all => { const time = all >> place & unlimited; return time === unlimited ? Infinity : time ? time / 100 : 1; };

/** The quality, together with how dense the screen is if that matters: see native/options.h. `raw` is the result if its size is known already. A source
    can have fewer pixels than somebody asked for. */
export function qualityOf({ quality, dense, width, height }, raw) {
    if (!dense) return quality;
    const share = raw && (width || height) ? Math.min(1, Math.max(width ? raw.width / width : 0, height ? raw.height / height : 0)) : 1;
    return quality + 128 * Math.round(100 * dense * share);
}

/** Both bounds for the C functions. `place` says where the part is that fills them, in 65536ths of what is left out: see native/options.h. `true` means that
    the rest is gone already. */
export const boundsOf = ({ width, height, place }) => place ? [width, height].map((side, i) => side + (place === true ? 65538 : place[i] + 1) * 16384) : [width, height];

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
    // Who wants the smallest file has time, unless there is a number.
    const { cpuMs = values.effort === "small" ? Infinity : 10 } = values;
    return cpuMs === 10 ? all : all | Math.min(unlimited, Math.max(1, Math.round(10 * cpuMs))) << place;
}
