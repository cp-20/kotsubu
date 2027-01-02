import { MAX_INPUT_BYTES, SURE_BYTES, KotsubuError } from "../errors.mjs";

/** From this size on, it can pay to begin before everything is here. That depends on the format, and from LARGE on, nobody is asked again. */
export const LEAST = 256 << 10, LARGE = 1 << 20;
/** So many bytes come at once from a reader that fills a buffer. */
export const PIECE = 64 << 10;

/** What readInput() gives if not all bytes are here: an Arriving of arriving.mjs. Only parts that can begin early bring that file along. */
export class Source {}

// A different realm has its own constructors. The built-in getters still
// recognize its bytes, and distinguish ArrayBuffer from shared memory.
const byteLength = Object.getOwnPropertyDescriptor(ArrayBuffer.prototype, "byteLength").get;
const arrayName = Object.getOwnPropertyDescriptor(Object.getPrototypeOf(Uint8Array.prototype), Symbol.toStringTag).get;

function isArrayBuffer(value) {
    if (value instanceof ArrayBuffer) return true;
    try {
        byteLength.call(value);
        return true;
    } catch {
        return false;
    }
}

function isBytes(value) {
    if (arrayName.call(value) !== "Uint8Array" || !isArrayBuffer(value.buffer)) return false;
    if (value.byteLength) return true;
    // An empty chunk is fine, but a detached or out-of-bounds view also
    // reports zero bytes. Creating an iterator checks that the view is live.
    try {
        value.values();
        return true;
    } catch {
        return false;
    }
}

function unknown() {
    throw new KotsubuError("INVALID_INPUT", "Expected a Uint8Array, ArrayBuffer, or readable byte stream.");
}

// Buffers that this thread has made, or that a reader gave back. In Node.js 22, a whole process ends if transfer() changes the length of one that came from another thread.
const mine = new WeakSet();
/** Nobody else uses the buffer of these bytes, and it's from this thread. So it may grow. */
export function owned(bytes) {
    mine.add(bytes.buffer);
    return bytes;
}
/** These bytes, which start at the beginning of their buffer, in one of another length. All of src/ does that here, see test/transfer.test.mjs. transfer() can often
 * extend a large block where it is, so that is faster than a copy. Any buffer of somebody else stays as it is. */
export function resized(bytes, length) {
    if (mine.has(bytes.buffer)) return owned(new Uint8Array(bytes.buffer.transfer(length)));
    const copy = owned(new Uint8Array(length));
    copy.set(bytes.length > length ? bytes.subarray(0, length) : bytes);
    return copy;
}
/** These bytes, and what is free behind them if their buffer is ours */
export const roomy = bytes => mine.has(bytes.buffer) ? new Uint8Array(bytes.buffer) : bytes;
/** Nobody needs these bytes any more. So their memory goes at once, and not when the garbage collector finds it. */
export const gone = bytes => void bytes?.buffer.transfer?.(0);

export function checkLength(n, most = MAX_INPUT_BYTES) {
    if (n > most) throw new KotsubuError("LIMIT_EXCEEDED", `Input exceeds ${most % 2 ** 20 ? most + " bytes" : most / 2 ** 20 + " MiB"}.`);
    if (!n) throw new KotsubuError("INVALID_INPUT", "The input image is empty.");
}

// The first buffer for a stream, which is enough for most files. It stays for the next
// one, because new memory of this size takes 0.2 ms, and a small drawing only needs
// 1.3 ms in all. For a larger file it grows four times, but by at most 2 MiB at once, and by half above 8 MiB, and not beyond what somebody has said.
const START = 512 << 10, STEP = 2 << 20;
let spare;

// workerd's own streams give 4 KB at a time to an ordinary reader. For a photo of
// 5 MB, these 1,300 pieces take longer than half of its conversion. Another reader
// fills a buffer of ours, however small the parts are that arrive. Only workerd's
// has readAtLeast(). Other systems have such a reader, too, but some streams there
// never answer it when they end, and their pieces are large anyway.
export function open(stream) {
    if (stream.locked) throw new KotsubuError("INVALID_INPUT", "The image stream is locked.");
    try {
        const reader = stream.getReader({ mode: "byob" });
        if (reader.readAtLeast) return reader;
        reader.releaseLock();
    } catch {}
    const reader = stream.getReader();
    if (typeof reader?.read !== "function") unknown();
    return reader;
}

/** The next bytes of a stream, or nothing at its end. `own` is a buffer for a reader that fills one. Its place in there says how many bytes it has already. */
export async function more(reader, own, used) {
    if (own) {
        const { value, done } = await reader.readAtLeast(own.length - used, own.subarray(used));
        // The buffer has moved into the answer.
        return { own: owned(new Uint8Array(value.buffer)), value, done };
    }
    const { value, done } = await reader.read();
    if (!done && !isBytes(value))
        throw new KotsubuError("INVALID_INPUT", "Expected a stream of Uint8Array chunks.");
    return { value, done };
}

async function readStream(stream, { size = 0, turn, most, opens } = {}) {
    const reader = open(stream), direct = !!reader.readAtLeast;
    return collect(reader, direct, new Uint8Array(0), 0, { size, turn, most, opens });
}

// Who converts something in this thread right now, also while the source comes. One that has ended with its request never leaves, so nobody counts for longer than this.
const now = new Set(), LONGEST = 10_000;
/** `work` as one of them */
export async function counted(work) {
    const one = { since: Date.now() };
    now.add(one);
    try { return await work(); } finally { now.delete(one); }
}
/** Whether there is more than one */
export function several() {
    for (const one of now) if (one.since < Date.now() - LONGEST) now.delete(one);
    return now.size > 1;
}

/** All bytes of a stream, of which the first `used` are in `bytes` already. If it's a large one, `opens` gets its start and how many bytes are
 * sure or promised. If somebody can begin with that, it gives the function that makes a Source. */
export async function collect(reader, direct, bytes, used, { size = 0, turn, most, opens }) {
    // More than somebody has said, or more than is sure
    const limit = size > 0 && size < SURE_BYTES ? size + 1 : SURE_BYTES;
    let goes = false;
    // Make room for at least this many bytes.
    function grow(needed) {
        const room = Math.max(needed, needed > SURE_BYTES ? Math.min(MAX_INPUT_BYTES, used + (used >> 1)) : Math.min(SURE_BYTES, 4 * used, used + STEP, opens && used < LARGE ? LARGE : Infinity, size > used ? size + 1 : Infinity));
        bytes = resized(bytes, room);
    }
    async function wait() {
        const ready = turn?.();
        turn = undefined;
        await ready;
    }
    // Somebody says that the file is large.
    async function large() {
        checkLength(size);
        await wait();
        // One more, so that the end shows before there has to be more room
        const room = Math.min(size, MAX_INPUT_BYTES) + 1;
        if (room > bytes.length) bytes = resized(bytes, room);
    }
    try {
        if (size > SURE_BYTES && !opens) await large();
        for (;;) {
            const sure = Math.max(used, size);
            if (opens && used && sure >= LEAST) {
                const begin = opens(bytes.subarray(0, used), sure);
                if (begin) {
                    goes = true;
                    return begin(reader, direct, bytes.subarray(0, used), { size, turn });
                }
                if (sure >= LARGE) opens = undefined;
                if (size > SURE_BYTES) await large();
            }
            if (used >= limit && turn) await wait();
            if (direct) {
                if (!bytes.length) {
                    // Another stream that arrives at the same time gets one of its own.
                    bytes = opens && size >= LARGE ? new Uint8Array(PIECE) : spare ?? new Uint8Array(START);
                    if (bytes === spare) spare = undefined;
                } else if (used === bytes.length) {
                    // At the limit, one more byte shows that the file is too large.
                    grow(used + 1);
                }
                const { own, value, done } = await more(reader, bytes, used);
                bytes = own;
                used += value.length;
                if (used) checkLength(used, most);
                if (done) break;
            } else {
                const { value, done } = await more(reader);
                if (done) break;
                if (!value.length) continue;
                const needed = used + value.length;
                // Some streams give everything at once, such as that of a Blob in Node.js.
                checkLength(needed, (needed > MAX_INPUT_BYTES && opens?.(used ? bytes.subarray(0, used) : value, Math.max(needed, size))?.most) || most);
                if (needed > bytes.length) grow(needed);
                bytes.set(value, used);
                used = needed;
            }
        }
        checkLength(used);
        const data = bytes.subarray(0, used);
        if (!direct || bytes.length !== START) return data;
        const own = data.slice();
        // The next stream may be of somebody else, and its code can look into this buffer.
        bytes.fill(0);
        spare = bytes;
        return own;
    } catch (error) {
        // A tee may not settle cancellation until its other branch finishes.
        reader.cancel(error).catch(() => {});
        throw error;
    } finally {
        if (!goes) reader.releaseLock();
    }
}

// `size` is what somebody has said about a stream. It doesn't have to be true. `turn` is called once before more than that or
// more than SURE_BYTES are in memory, and the rest stays where it is until its promise is fulfilled. With `opens`, the result can be a
// Source. Without it, a stream with more than `most` bytes is an error.
export function readInput(input, told) {
    if (input instanceof Source) return input;
    if (isBytes(input)) {
        checkLength(input.byteLength, input.byteLength > MAX_INPUT_BYTES ? told?.opens?.(input, input.byteLength)?.most : undefined);
        return input;
    }
    // Streams can come from another realm or from another implementation.
    if (typeof input?.getReader === "function") return readStream(input, told);
    // A detached one has no bytes, and no view.
    if (isArrayBuffer(input)) return readInput(input.byteLength ? new Uint8Array(input) : new Uint8Array(0), told);
    // A Blob, such as a file of a form
    if (typeof input?.arrayBuffer === "function" && typeof input.size === "number") {
        // Nobody can have all of such a file, but a part of it at a time.
        if (input.size > MAX_INPUT_BYTES && told?.opens) return readStream(input.stream(), { ...told, size: input.size });
        checkLength(input.size);
        return input.arrayBuffer().then(all => new Uint8Array(all));
    }
    unknown();
}
