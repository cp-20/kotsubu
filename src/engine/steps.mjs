import { convertComing } from "./core.mjs";
import { jpegStart } from "./policy.mjs";

/**
 * The formats whose files become a picture while they come. For each of them:
 * - `fits(p)`: whether that is so with these options. It's asked before anything else, and the answer doesn't depend on the file.
 * - `needs(p)`: the modules for it. Nobody else gets these instances until it's done.
 * - `start(found, p, source)`: a machine for follow() in arriving.mjs, or nothing. `source.head` has the first bytes, and `source.size` what somebody has
 *   said about all of them.
 * The result has to be the same as from all bytes at once. So a machine that finds out later that it isn't gives all bytes back: { again: bytes }.
 */
export const steps = {
    jpeg: {
        fits: p => !p.careful,
        needs: () => ["core"],
        // The reader wants the start marker at once.
        start: ({ core }, p, source) => jpegStart(source.head) ? undefined : convertComing(core, source, p),
    },
};
