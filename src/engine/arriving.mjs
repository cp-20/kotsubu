// A large source that is still on its way. Whoever can read it from the start begins with the bytes that are there, and is done shortly after the last
// one has come. Then nobody needs to have all of the file in memory, either.
import { KotsubuError } from "../errors.mjs";

/** From this size on, it can pay to begin before everything is here. That depends on the format, and from LARGE on, nobody is asked again. */
export const LEAST = 256 << 10, LARGE = 1 << 20;
/** So many bytes come at once from a reader that fills a buffer. */
export const PIECE = 64 << 10;

export class Arriving {
    #reader; #own; #input; #first; #turn; #most; #keeps = false; #kept; #used = 0; #ended = false;
    /** Only for input.mjs. `head`: the first bytes. `size`: how many there are, or 0 if nobody has said it. It doesn't have to be true. `turn`: see readInput(). `most`: so many
        bytes may come. */
    constructor(reader, direct, head, { size, turn, most }, input) {
        this.#reader = reader;
        this.#own = direct ? new Uint8Array(PIECE) : undefined;
        this.#input = input;
        this.#turn = turn;
        this.#most = most;
        this.#first = this.head = head;
        this.size = size;
    }
    /** Whether large files wait for each other */
    get waits() { return !!this.#turn; }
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
            if (!bytes?.length) {
                this.#reader.releaseLock();
                return;
            }
            const at = this.#used;
            this.#input.checkLength(this.#used += bytes.length, this.#most);
            if (this.#keeps) {
                this.#kept ??= new Uint8Array(Math.max(this.size, this.#used));
                if (this.#kept.length < this.#used) this.#kept = new Uint8Array(this.#kept.buffer.transfer(Math.max(this.#used, 2 * at)));
                this.#kept.set(bytes, at);
            }
            return bytes;
        } catch (error) {
            this.stop(error);
            throw error;
        }
    }
    /** From the start on, all bytes stay here, too, because somebody needs the whole file later. */
    keep() { this.#keeps = true; }
    get keeps() { return this.#keeps; }
    /** That file, once follow() has a result. It belongs to the caller then. */
    take() {
        const all = this.#kept;
        this.#kept = undefined;
        return all.buffer.byteLength === this.#used ? all : new Uint8Array(all.buffer.transfer(this.#used));
    }
    /** The whole file, for those who can't go on with a part of it. `before`: all bytes that next() has given, in a buffer of their own */
    async all(before = new Uint8Array(0)) {
        if (before.length !== this.#used) throw new KotsubuError("CODEC_ERROR", "Some bytes of the source are gone.");
        const first = this.#first ?? new Uint8Array(0);
        let bytes = before.length ? before : first, used;
        if (before.length && first.length) {
            bytes = new Uint8Array(before.length + first.length);
            bytes.set(before);
            bytes.set(first, before.length);
        }
        used = bytes.length;
        this.#first = undefined;
        if (this.#ended) this.#reader.releaseLock();
        else {
            // It grows from here on. Nobody else sees this buffer, neither the first one of collect() nor a copy.
            bytes = await this.#input.collect(this.#reader, !!this.#own, new Uint8Array(bytes.buffer), used, { size: this.size, turn: this.#turn });
        }
        this.#kept = bytes;
        this.#used = bytes.length;
        return bytes;
    }
    /** Nobody needs what is here any more. So its memory goes at once, and not when the garbage collector finds it. */
    drop() { this.#kept?.buffer.transfer(0); }
    /** Nobody needs the rest. */
    stop(reason) {
        // A tee may not settle cancellation until its other branch finishes.
        this.#reader.cancel(reason).catch(() => {});
        try { this.#reader.releaseLock(); } catch {}
    }
}

/**
 * Give a machine the bytes as they come. `take(bytes, ended)` goes as far as it can, and returns nothing as long as it needs more. Its result
 * can also be { again: bytes } with a copy of all bytes until then: this source needs another way, which begins with the first one. `end` is always called, and
 * `moves` each time that something has come.
 */
export async function follow(source, { take, end }, moves) {
    let done = false;
    try {
        for (;;) {
            const bytes = await source.next();
            moves?.();
            const result = take(bytes ?? new Uint8Array(0), !bytes);
            if (result) {
                done = !!result.again || !bytes;
                // Who needs the whole file needs the end, too.
                while (source.keeps && !done) done = !await source.next();
                return result;
            }
            if (!bytes) throw new KotsubuError("CODEC_ERROR", "The codec waits for more than the whole source.");
        }
    } finally {
        if (!done) source.stop();
        end?.();
    }
}
