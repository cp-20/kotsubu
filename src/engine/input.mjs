import { MAX_INPUT_BYTES, KotsubuError } from "../errors.mjs";
import { beginFlow } from "./flow.mjs";
import { identify } from "./policy.mjs";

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

// Only speculate when the transport is slower than 16 KiB/ms. The prefix
// and the final output are retained until we know the true input length.
function worthwhile(bytes, kind) {
    switch (kind) {
        case "png": {
            const dimensions = new DataView(bytes.buffer, bytes.byteOffset, bytes.length);
            return Math.max(dimensions.getUint32(16), dimensions.getUint32(20)) > 256 &&
                !(bytes.at(-2) === 0x60 && bytes.at(-1) === 0x82);
        }
        case "jpeg": return !(bytes.at(-2) === 0xff && bytes.at(-1) === 0xd9);
        case "gif": return bytes.at(-1) !== 0x3b;
        default: return false;
    }
}

async function readStream(stream, options, pool) {
    if (stream.locked) throw new KotsubuError("INVALID_INPUT", "The image stream is locked.");
    const reader = stream.getReader();
    if (typeof reader?.read !== "function") unknown();
    let flow, first, used = 0, fed = 0, batch = 32768;
    let consider = pool && options.format === "webp" && options.width && options.height &&
        options.width <= 1024 && options.height <= 1024;
    let bytes = new Uint8Array(0);
    try {
        let next = reader.read();
        for (;;) {
            const { value, done } = await next;
            if (done) break;
            if (!isBytes(value))
                throw new KotsubuError("INVALID_INPUT", "Expected a stream of Uint8Array chunks.");
            if (!value.length) {
                next = reader.read();
                continue;
            }
            const needed = used + value.length;
            checkLength(needed);
            if (bytes.length < needed) {
                const grown = new Uint8Array(Math.min(MAX_INPUT_BYTES, Math.max(needed, 2 * used)));
                grown.set(bytes.subarray(0, used));
                bytes = grown;
            }
            bytes.set(value, used);
            used = needed;
            if (consider) {
                const now = Date.now();
                first ??= now;
                if (used >= 16384 && now - first >= 2 && used <= (now - first) * 16384) {
                    consider = false;
                    const prefix = bytes.subarray(0, used);
                    const kind = identify(prefix);
                    if (worthwhile(prefix, kind)) {
                        if (kind === "gif") batch = 8192;
                        flow = await beginFlow(pool, kind, options);
                    }
                }
            }
            next = reader.read();
            if (flow && used - fed >= batch) {
                if (flow.push(bytes.subarray(fed, used)) < 0) {
                    flow.close();
                    flow = undefined;
                }
                fed = used;
            }
        }
        checkLength(used);
        const data = bytes.subarray(0, used);
        if (flow && (used === fed || flow.push(data.subarray(fed)) >= 0))
            return { data, output: flow.finish(data) };
        return { data };
    } catch (error) {
        // A tee may not settle cancellation until its other branch finishes.
        reader.cancel(error).catch(() => {});
        throw error;
    } finally {
        flow?.close();
        reader.releaseLock();
    }
}

export function readInput(input, options, pool) {
    if (isBytes(input)) {
        checkLength(input.byteLength);
        return { data: input };
    }
    // Streams can come from another realm or from another implementation.
    if (typeof input?.getReader === "function") return readStream(input, options, pool);
    if (isArrayBuffer(input)) {
        checkLength(input.byteLength);
        return { data: new Uint8Array(input) };
    }
    unknown();
}
