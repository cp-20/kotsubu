// A large source that is still on its way. Whoever can read it from the start begins with the bytes that are there, and is done shortly after the last
// one has come. Then nobody needs to have all of the file in memory, either.
import { KotsubuError } from "../errors.mjs";

/** So many bytes come at once from a reader that fills a buffer. */
export const PIECE = 64 << 10;

export class Arriving {
    #reader; #own; #input; #first; #used = 0; #ended = false;
    /** Only for input.mjs. `head`: the first bytes. `size`: how many there are, or 0 if nobody has said it. It doesn't have to be true. */
    constructor(reader, direct, head, size, input) {
        this.#reader = reader;
        this.#own = direct ? new Uint8Array(PIECE) : undefined;
        this.#input = input;
        this.#first = this.head = head;
        this.size = size;
    }
    /** How many bytes next() has given until now */
    get used() { return this.#used; }
    /** The next bytes, as long as nobody asks again, or nothing at the end */
    async next() {
        try {
            let bytes = this.#first;
            this.#first = this.head = undefined;
            while (!bytes?.length && !this.#ended) {
                const { own, value, done } = await this.#input.more(this.#reader, this.#own, 0);
                this.#own = own;
                this.#ended = done;
                bytes = value;
            }
            if (bytes?.length) this.#input.checkLength(this.#used += bytes.length);
            else this.#reader.releaseLock();
            return bytes?.length ? bytes : undefined;
        } catch (error) {
            this.stop(error);
            throw error;
        }
    }
    /** The whole file, for those who can't go on with a part of it. `before`: all bytes that next() has given, in memory of their own */
    async all(before = new Uint8Array(0)) {
        if (before.length !== this.#used) throw new KotsubuError("CODEC_ERROR", "Some bytes of the source are gone.");
        const first = this.#first ?? new Uint8Array(0);
        let bytes = before.length ? before : first;
        if (before.length && first.length) {
            bytes = new Uint8Array(before.length + first.length);
            bytes.set(before);
            bytes.set(first, before.length);
        }
        this.#first = undefined;
        if (this.#ended) {
            this.#reader.releaseLock();
            return bytes;
        }
        // It grows from here on, so it needs a buffer that nobody else sees.
        if (bytes.length !== bytes.buffer.byteLength) bytes = bytes.slice();
        return this.#input.collect(this.#reader, !!this.#own, bytes, bytes.length, { size: this.size });
    }
    /** Nobody needs the rest. */
    stop(reason) {
        // A tee may not settle cancellation until its other branch finishes.
        this.#reader.cancel(reason).catch(() => {});
        try { this.#reader.releaseLock(); } catch {}
    }
}

/**
 * Give a machine the bytes as they come. `take(bytes, ended)` goes as far as it can, and returns nothing as long as it needs more. Its result
 * can also be { again: bytes } with a copy of all bytes until then: this source needs another way, which begins with the first one. `end` is always called.
 */
export async function follow(source, { take, end }) {
    let done = false;
    try {
        for (;;) {
            const bytes = await source.next(), result = take(bytes ?? new Uint8Array(0), !bytes);
            if (result) {
                done = !!result.again || !bytes;
                return result;
            }
            if (!bytes) throw new KotsubuError("CODEC_ERROR", "The codec waits for more than the whole source.");
        }
    } finally {
        if (!done) source.stop();
        end?.();
    }
}
