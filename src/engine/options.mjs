// The options with a few values, by their names. The first value is the default, and native/options.h has all of them in
// the same order. So a new name only needs a change here and in index.d.mts.
export const choices = {
    effort: ["balanced", "fast", "small"],
    colors: ["auto", "simple", "fine"],
    lossless: ["auto", true, "near", false],
};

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
