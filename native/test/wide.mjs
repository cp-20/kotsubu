// The C functions can do more than callers can ask for: the short search "fast", whole or halved colors, and any time. The package uses all of it
// in some cases, so its tests ask for it by name: `colors`, `cpuMs`, and `effort` and `lossless` with all values of `choices` in src/engine/options.mjs.

/** These options as the package takes them, with the choices for the C functions in `_` */
export function own({ effort, colors, cpuMs, lossless, ...options } = {}) {
    const all = { ...effort !== undefined && { effort }, ...colors !== undefined && { colors }, ...cpuMs !== undefined && { cpuMs }, ...lossless !== undefined && lossless !== true && { lossless } };
    // Who wants the smallest file has time, unless there is a number.
    return { ...options, ...lossless === true && { lossless }, _: { effort: "balanced", ...effort === "small" && { cpuMs: Infinity }, ...all } };
}
/** convert() or optimize() with such options */
export const wide = call => (input, options) => call(input, own(options));
/** The whole package with such options */
export const widely = api => ({ ...api, ...api.convert && { convert: wide(api.convert) }, ...api.optimize && { optimize: wide(api.optimize) } });
