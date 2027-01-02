import { SURE_BYTES } from "../errors.mjs";
import { nobodyChose } from "../engine/options.mjs";

/**
 * The first visitor shouldn't wait for the smallest file. Only the search for a small AVIF file takes long, about ten times as long as the usual one for a
 * still picture. So that one comes later, when nobody waits. All other files are small at once, and so are those from GIF animations, where it
 * hardly takes longer. One `frame` of them is a still picture.
 */
const waits = (bytes, { format, accept, frame }) => (format === "avif" || !!accept?.includes("avif")) && (bytes[0] !== 0x47 || frame !== undefined);
// A large picture could take many seconds, and nobody else would get one from the same thread meanwhile. With so many, files with up to 1.5 megapixels get the whole search.
const MOST_MS = 2000;
// So long a source stays at most. Whoever asks for the second file does it right after the first one, and doesn't wait longer, as Cloudflare ends a Worker 30 s after its answer.
const KEEP_MS = 30_000;

/** The options for the smallest file, when nobody waits */
export const smallest = options => ({ ...options, effort: "small", _: { cpuMs: MOST_MS } });
/** How many bytes are in there. Counted each time, so that only what is really there counts. */
export const held = stock => { let sum = 0; for (const { size, bytes, made } of stock) sum += size ?? bytes?.length ?? made.data.length; return sum; };

/**
 * `first` and `second` convert bytes, the second one when there is time. The sources stay here in between, up to `most` bytes altogether, so that nobody has to
 * get them again. Others just keep their first file. Those with the same `stock` share these bytes. None of them has to take its sources out again: one that has
 * ended can't. `second` also gets what `improve` was.
 */
export function later({ first, second, most, stock = new Set() }) {
    const all = new Map();
    const clean = () => {
        for (const one of stock) if (one.since < Date.now() - KEEP_MS) stock.delete(one);
        for (const [key, one] of all) if (!stock.has(one)) all.delete(key);
    };
    return {
        /** A file for the first visitor. With `improve`, somebody will ask for a better one right after that. It's `unfinished` if there is only no room for that now. */
        async make(source, { key, options, improve }) {
            const open = nobodyChose(options), two = open && waits(source.head ?? source, options), settings = { ...options, ...open && { effort: two ? "balanced" : "small" } }, fits = size => size <= SURE_BYTES && held(stock) + size <= most;
            const one = { options, improve, since: Date.now() };
            clean();
            // A source that is still coming has to know before its first bytes go. Its place is taken from now on.
            const coming = !!source.head, size = coming ? source.size || SURE_BYTES : source.length, keeps = coming && two && improve && !all.has(key) && fits(size);
            if (keeps) {
                one.size = size;
                stock.add(one);
                source.keep();
            }
            try {
                one.made = await first(source, settings);
            } catch (error) {
                stock.delete(one);
                throw error;
            }
            clean();
            one.size = undefined;
            one.since = Date.now();
            if (coming ? !keeps || source.used > SURE_BYTES || all.has(key) : !two || !improve || all.has(key) || !fits(size)) {
                stock.delete(one);
                return two && improve && !all.has(key) && (coming ? source.used : size) <= SURE_BYTES ? { ...one.made, unfinished: true } : one.made;
            }
            // A copy, because the other one can have much more memory than it needs, and can belong to somebody else.
            one.bytes = coming ? source.take() : source.slice();
            all.set(key, one);
            stock.add(one);
            return one.made;
        },
        /** The best file until now, as long as another one may come and shortly after that. It's `rough` until there is an answer about the second one. */
        find(key) {
            clean();
            const one = all.get(key);
            return one && { ...one.made, ...one.ended ? one.ended === "no time" && { unfinished: true } : { rough: true } };
        },
        /** If improve() can have an answer for this one */
        knows: key => all.has(key),
        /** The smaller file, which is the same for all who ask. It's null if there is none, and nothing if there was no time to look for it. */
        improve(key) {
            const one = all.get(key);
            return one ? one.coming ??= (async () => {
                try {
                    // `second` may send them to somebody else. They count all the same until there is an answer.
                    const { bytes } = one;
                    one.size = bytes.length;
                    one.bytes = undefined;
                    const made = await second(bytes, smallest(one.options), one.improve);
                    if (!made) { one.ended = "no time"; return; }
                    if (made.data.length >= one.made.data.length) return null;
                    // Somebody can come before the cache has it.
                    return one.made = made;
                } finally {
                    // Its place is free for the next one at once. Only the file stays until `clean`.
                    one.size = undefined;
                    one.ended ??= "done";
                }
            })() : Promise.resolve();
        },
    };
}
