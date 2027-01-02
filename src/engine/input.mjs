import { MAX_INPUT_BYTES, SURE_BYTES, KotsubuError } from "../errors.mjs";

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

function checkLength(n, most = MAX_INPUT_BYTES) {
    if (n > most) throw new KotsubuError("LIMIT_EXCEEDED", most === MAX_INPUT_BYTES ? "Input exceeds 32 MiB." : `Input exceeds ${most} bytes.`);
    if (!n) throw new KotsubuError("INVALID_INPUT", "The input image is empty.");
}

// The first buffer for a stream, which is enough for most files. It stays for the next
// one, because new memory of this size takes 0.2 ms, and a small drawing only needs
// 1.3 ms in all. For a larger file it grows four times, but by at most 2 MiB at once, and by half above 8 MiB.
const START = 512 << 10, STEP = 2 << 20;
let spare;

// workerd's own streams give 4 KB at a time to an ordinary reader. For a photo of
// 5 MB, these 1,300 pieces take longer than half of its conversion. Another reader
// fills a buffer of ours, however small the parts are that arrive. Only workerd's
// has readAtLeast(). Other systems have such a reader, too, but some streams there
// never answer it when they end, and their pieces are large anyway.
function open(stream) {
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

async function readStream(stream, { size = 0, turn, most } = {}) {
    const reader = open(stream), direct = !!reader.readAtLeast;
    // More than somebody has said, or more than is sure
    const limit = size > 0 && size < SURE_BYTES ? size + 1 : SURE_BYTES;
    let bytes = new Uint8Array(0), used = 0;
    // Make room for at least this many bytes. transfer() can often extend a large
    // block where it is, so this is faster than a copy.
    function grow(needed) {
        const size = Math.max(needed, needed > SURE_BYTES ? Math.min(MAX_INPUT_BYTES, used + (used >> 1)) : Math.min(SURE_BYTES, 4 * used, used + STEP));
        bytes = new Uint8Array(bytes.buffer.transfer(size));
    }
    async function wait() {
        const ready = turn?.();
        turn = undefined;
        await ready;
    }
    try {
        if (size > SURE_BYTES) {
            await wait();
            // One more, so that the end shows before there has to be more room
            bytes = new Uint8Array(Math.min(size, MAX_INPUT_BYTES) + 1);
        }
        for (;;) {
            if (used >= limit && turn) await wait();
            if (direct) {
                if (!bytes.length) {
                    // Another stream that arrives at the same time gets one of its own.
                    bytes = spare ?? new Uint8Array(START);
                    spare = undefined;
                } else if (used === bytes.length) {
                    // At the limit, one more byte shows that the file is too large.
                    grow(used + 1);
                }
                const room = bytes.length - used;
                const { value, done } = await reader.readAtLeast(room, bytes.subarray(used));
                // The buffer has moved into the answer.
                bytes = new Uint8Array(value.buffer);
                used += value.length;
                if (used) checkLength(used, most);
                if (done) break;
            } else {
                const { value, done } = await reader.read();
                if (done) break;
                if (!isBytes(value))
                    throw new KotsubuError("INVALID_INPUT", "Expected a stream of Uint8Array chunks.");
                if (!value.length) continue;
                const needed = used + value.length;
                checkLength(needed, most);
                if (needed > bytes.length) grow(needed);
                bytes.set(value, used);
                used = needed;
            }
        }
        checkLength(used);
        const data = bytes.subarray(0, used);
        if (!direct || bytes.length > START) return data;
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
        reader.releaseLock();
    }
}

// `size` is what somebody has said about a stream. It doesn't have to be true. `turn` is called once before more than that or
// more than SURE_BYTES are in memory, and the rest stays where it is until its promise is fulfilled. A stream with more than `most` bytes is an error.
export function readInput(input, told) {
    if (isBytes(input)) {
        checkLength(input.byteLength);
        return input;
    }
    // Streams can come from another realm or from another implementation.
    if (typeof input?.getReader === "function") return readStream(input, told);
    if (isArrayBuffer(input)) {
        checkLength(input.byteLength);
        return new Uint8Array(input);
    }
    unknown();
}
