// A large JPEG file becomes a picture while it comes: the rows that are there get smaller at once. So nobody ever has the whole file in linear memory. See coming.c.
import { MOST_COMING_BYTES } from "../errors.mjs";
import { arrival } from "./arriving.mjs";
import { result, targetOf } from "./core.mjs";
import { LARGE, PIECE } from "./input.mjs";
import { boundsOf, qualityOf } from "./options.mjs";
import { jpegStart } from "./policy.mjs";

/** A machine for follow() in arriving.mjs */
function convertComing(v, source, p) {
    const target = targetOf(p);
    if (target === undefined || !v._coming_start(source.size, source.head.length, ...boundsOf(p), qualityOf(p), target | p.ways)) return;
    // Each piece costs a bit. So there are fewer if nobody waits for them.
    const size = source.whole ? 4 * PIECE : PIECE;
    return {
        take(bytes, ended) {
            for (let i = 0; i < bytes.length || ended; i += size) {
                const part = bytes.subarray(i, i + size), last = ended && i + size >= bytes.length, at = v._coming_room(part.length);
                if (at) v.HEAPU8.set(part, at);
                const state = at ? v._coming_step(part.length, last) : 2;
                if (state === 1) return result(v, v._coming_result(), p, true);
                if (state === 2 && source.whole) return { again: source.whole };
                if (state === 2) {
                    const start = v._coming_bytes(), length = v._coming_length(), rest = at ? bytes.subarray(i + size) : bytes.subarray(i), all = new Uint8Array(length + rest.length);
                    all.set(v.HEAPU8.subarray(start, start + length));
                    all.set(rest, length);
                    return { again: all };
                }
            }
        },
        end: () => v._coming_end(),
    };
}

/** A large JPEG file that is all there. So the module only needs memory for a part of it at a time. Returns nothing if this file needs the usual way. */
function convertLarge(v, bytes, p) {
    const machine = convertComing(v, { size: bytes.length, head: bytes, whole: bytes }, p);
    if (!machine) return;
    try {
        const result = machine.take(bytes, false) ?? machine.take(new Uint8Array(0), true);
        // The usual way says what is wrong.
        return result.again || result.status ? undefined : result;
    } finally {
        machine.end();
    }
}

/** See steps.mjs. */
export const jpeg = arrival({
    least: LARGE,
    most: MOST_COMING_BYTES,
    fits: p => !p.careful,
    needs: () => ["core"],
    // The reader wants the start marker at once.
    start: ({ core }, p, source) => jpegStart(source.head) ? undefined : convertComing(core, source, p),
    whole: convertLarge,
});
