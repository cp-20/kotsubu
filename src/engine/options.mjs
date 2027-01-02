// What the C functions can choose, by name. The first value is the default, and native/options.h has all of them in the same order.
// Callers only have a part of it, see `asked`.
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

/** The efforts for callers: what the C functions get, with the ms that a conversion should take on Cloudflare. "fast" is the default. */
const efforts = { __proto__: null, fast: { effort: "balanced", cpuMs: 10 }, balanced: { effort: "balanced", cpuMs: Infinity }, small: { effort: "small", cpuMs: Infinity } };
/** Why an option of older versions is an error, with what to write instead */
const GONE = {
    __proto__: null,
    cpuMs: 'The option cpuMs is gone. Use effort: "balanced" or "small", which have as much time as they need. The default, "fast", is for 10 ms of CPU time.',
    colors: "The option colors is gone. Leave it out: this now always follows from the format, the quality and the source. For time against bytes, use effort.",
};
/** What is wrong with the names and values of these options, or nothing. */
export function wrong({ effort, lossless, ...others }) {
    for (const name in GONE) if (Object.hasOwn(others, name)) return GONE[name];
    if (effort !== undefined && !(typeof effort === "string" && efforts[effort])) return `The option effort is ${Object.keys(efforts).map(name => `"${name}"`).join(", ").replace(/, ([^,]*)$/, " or $1")}.`;
    if (lossless !== undefined && lossless !== true) return "The option lossless can only be true. Leave it out to get the smaller kind of file, or use effort for time against bytes.";
}
/** The choices for the C functions, from these options. Those in `_` are only for other parts of this package, such as src/serve, and for its tests. */
export const asked = ({ effort = "fast", lossless, _ }) => ({ ...efforts[effort], lossless, ..._ });
/** For those who keep their results: a conversion has all its time if nobody has chosen an effort. The empty `_` tells later.mjs that nobody has. It may become JSON on its way. */
export const patiently = options => options.effort ? options : { ...options, effort: "balanced", _: {} };
export const nobodyChose = ({ effort, _ }) => !effort || !!_;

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
