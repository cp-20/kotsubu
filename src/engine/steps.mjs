import { identify } from "./policy.mjs";

/**
 * The formats whose files become a picture while they come, by the parts that read them. Each of these parts has `arrives`, which arrival() in arriving.mjs makes of this:
 * - `least`: smaller files aren't worth it. Nobody waits long for their bytes, so that only pays if a format needs much time.
 * - `most`: how many bytes such a file can have, if that is more than MAX_INPUT_BYTES. It needs a machine that never has all of them.
 * - `fits(p)`: whether that is so with these options. It's asked before anything else, and the answer doesn't depend on the file.
 * - `needs(p)`: the modules for it. Nobody else gets these instances until it's done.
 * - `alone`: there is only one of these at a time, because it needs much memory.
 * - `start(found, p, source)`: a machine for follow() in arriving.mjs, or nothing. `source.head` has the first bytes, and `source.size` what somebody has
 *   said about all of them.
 * - `whole(module, bytes, p)`: the same for a file that is all there, because that needs less memory. It gives nothing if this file needs the usual way.
 * The result has to be the same as from all bytes at once. So a machine that finds out later that it isn't gives all bytes back: { again: bytes }. If its result
 * only has pixels, `make(core, p)` writes the file, and then `end()` lets go of them.
 */
export const stepsOf = parts => Object.fromEntries(parts.filter(part => part.arrives).map(part => [part.reads, part.arrives]));

/** For inLine(): what opens a source with this start and so many bytes, if it's of such a format and large enough */
export const opening = steps => (start, size) => { const one = steps[identify(start)]; return size >= one?.least ? one.open : undefined; };
