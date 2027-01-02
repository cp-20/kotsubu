import { MAX_INPUT_BYTES, MOST_COMING_BYTES } from "../errors.mjs";
import { convertComing } from "./core.mjs";
import { identify, jpegStart } from "./policy.mjs";

/**
 * The formats whose files become a picture while they come. For each of them:
 * - `most`: how many bytes such a file can have, if that is more than MAX_INPUT_BYTES. It needs a machine that never has all of them.
 * - `fits(p)`: whether that is so with these options. It's asked before anything else, and the answer doesn't depend on the file.
 * - `needs(p)`: the modules for it. Nobody else gets these instances until it's done.
 * - `alone`: there is only one of these at a time, because it needs much memory.
 * - `start(found, p, source)`: a machine for follow() in arriving.mjs, or nothing. `source.head` has the first bytes, and `source.size` what somebody has
 *   said about all of them.
 * The result has to be the same as from all bytes at once. So a machine that finds out later that it isn't gives all bytes back: { again: bytes }.
 */
export const steps = {
    jpeg: {
        most: MOST_COMING_BYTES,
        fits: p => !p.careful,
        needs: () => ["core"],
        // The reader wants the start marker at once.
        start: ({ core }, p, source) => jpegStart(source.head) ? undefined : convertComing(core, source, p),
    },
};

/** How many bytes a file with this start can have if it is of such a format, and nothing for all others */
export const comes = start => { const own = steps[identify(start)]; return own && (own.most ?? MAX_INPUT_BYTES); };
