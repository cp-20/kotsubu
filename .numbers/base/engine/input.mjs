import { MAX_INPUT_BYTES, KotsubuError } from "../errors.mjs";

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

function checkLength(n) {
    if (n > MAX_INPUT_BYTES) throw new KotsubuError("LIMIT_EXCEEDED", "Input exceeds 8 MiB.");
    if (!n) throw new KotsubuError("INVALID_INPUT", "The input image is empty.");
}

// The first buffer for a stream, which is enough for most files. It stays for the next
// one, because new memory of this size takes 0.2 ms, and a small drawing only needs
// 1.3 ms in all. For a larger file it grows four times, but by at most 2 MiB at once.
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

async function readStream(stream) {
    const reader = open(stream), direct = !!reader.readAtLeast;
    let bytes = new Uint8Array(0), used = 0;
    // Make room for at least this many bytes. transfer() can often extend a large
    // block where it is, so this is faster than a copy.
    function grow(needed) {
        const size = Math.max(needed, Math.min(MAX_INPUT_BYTES, 4 * used, used + STEP));
        bytes = new Uint8Array(bytes.buffer.transfer(size));
    }
    try {
        for (;;) {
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
                if (used) checkLength(used);
                if (done) break;
            } else {
                const { value, done } = await reader.read();
                if (done) break;
                if (!isBytes(value))
                    throw new KotsubuError("INVALID_INPUT", "Expected a stream of Uint8Array chunks.");
                if (!value.length) continue;
                const needed = used + value.length;
                checkLength(needed);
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

export function readInput(input) {
    if (isBytes(input)) {
        checkLength(input.byteLength);
        return input;
    }
    // Streams can come from another realm or from another implementation.
    if (typeof input?.getReader === "function") return readStream(input);
    if (isArrayBuffer(input)) {
        checkLength(input.byteLength);
        return new Uint8Array(input);
    }
    unknown();
}
