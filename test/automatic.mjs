// Random requests with the option accept or quality "auto", and what the common module gets for them. Its tests are below the API, so they would
// only see the options that a caller names.
import { options } from "../src/api.mjs";
import { choices } from "../src/engine/options.mjs";
import { pick } from "../src/engine/pick.mjs";
import { own } from "../native/test/wide.mjs";

const formats = ["avif", "webp", "jpeg", "png"], usual = "webp";
const accepts = [null, "*/*", "image/webp,*/*", "image/avif,image/webp,image/apng,*/*;q=0.8", "image/avif;q=0, image/webp, image/png;q=0", ["avif", "webp"], ["jpeg", "png"]];

/** { asked, still, moving }: a request, and the options for the common module, for a still picture and for an animation. `random` is a chance() of sources.mjs. */
export function automatic({ some, one, often }) {
    for (;;) {
        const picks = often(80), format = picks ? undefined : one(formats), asked = { ...!picks && { format }, quality: often(40) ? "auto" : one([1, 60, 80, 90, 99, 100]) };
        for (const name in choices) if (often(40)) asked[name] = one(choices[name]);
        if (picks) asked.accept = often(30) ? formats.filter(() => some(2)) : one(accepts);
        else if (asked.quality !== "auto") continue;
        // Some entries have no writer for AVIF.
        const writes = new Set(often(85) ? formats : formats.slice(1));
        try {
            const p = options(own(asked), "convert", usual), still = p.formats ? pick(p, { writes, usual }) : p;
            // The API refuses this, too.
            if (!writes.has(p.formats ? "webp" : p.format) || still.lossless === true && still.format === "jpeg") continue;
            return { asked, still, moving: still.moving ?? still };
        } catch (error) {
            // Options that don't fit together
            if (error.code !== "INVALID_OPTIONS") throw error;
        }
    }
}

/** The size that an AVIF file of this result could have, so that the common module looks for a shorter WebP file, or 0 if it wouldn't. */
export const longAvif = ({ some }, p, { kind, most }) => p.format === "auto" && kind === "rgba" && most ? most + 1 + some(4 * most) : 0;
