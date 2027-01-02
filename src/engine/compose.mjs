import { createAPI } from "../api.mjs";
import { KotsubuError } from "../errors.mjs";
import { stepsOf } from "./steps.mjs";

/**
 * An API for some formats. Each part says what it `reads` or `writes`. If it has the name of a `module` for the pool, this is one
 * with a memory of its own, and all others share the one of the common module. `common` and `own` make the factories. `share` is for threads, see share.mjs.
 */
export function compose(parts, common, own, share) {
    if (!Array.isArray(parts) || !parts.every(part => part?.reads || part?.writes || part?.module))
        throw new KotsubuError("INVALID_OPTIONS", "Expected an array of parts, such as the default export of kotsubu/read/jpeg.");
    const all = [...new Set(parts)], of = kind => new Set(all.flatMap(part => part[kind] ?? []));
    return createAPI({
        core: common(all.filter(part => !part.module)),
        ...Object.fromEntries(all.filter(part => part.module).map(part => [part.module, own(part)])),
    }, { reads: of("reads").add("bmp"), writes: of("writes"), share, steps: stepsOf(all) });
}
