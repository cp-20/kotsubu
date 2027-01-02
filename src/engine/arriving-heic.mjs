// A HEIC photo consists of cells that don't need each other, see share.mjs. So the first ones become pixels while the others are still on their way.
import { MAX_INPUT_BYTES } from "../errors.mjs";
import { arrival } from "./arriving.mjs";
import { LEAST, PIECE } from "./input.mjs";
import { boundsOf } from "./options.mjs";
import { still } from "./render.mjs";
import { WAITS } from "./share.mjs";

// A status: it takes more bytes of the file to go on.
const NOT_HERE = 103;
// What tells where the cells are, and what comes before them, hardly ever has more bytes.
const MOST_BEFORE = 1 << 20;

/** The bytes of a source that somebody still needs. The first one has the place `from`, and the last one comes before `to`. */
class Kept {
    #parts = [];
    from = 0;
    to = 0;
    add(bytes) {
        this.#parts.push(bytes);
        this.to += bytes.length;
    }
    copy(from, to, memory, place) {
        let at = this.from;
        for (const part of this.#parts) {
            if (at < to && at + part.length > from) memory.set(part.subarray(Math.max(0, from - at), to - at), place + Math.max(0, at - from));
            at += part.length;
        }
    }
    all() {
        const all = new Uint8Array(this.to);
        this.copy(0, this.to, all, 0);
        return all;
    }
    /** With `own`, nobody else has these bytes. So their memory goes at once, and not when the garbage collector finds it. */
    drop(before, own) {
        while (this.#parts.length && this.from + this.#parts[0].length <= before) {
            const part = this.#parts.shift();
            this.from += part.length;
            if (own) part.buffer.transfer?.(0);
        }
    }
}

/**
 * A photo that is still coming, as a machine for follow() in arriving.mjs: each cell becomes pixels as soon as it's there, and then nobody needs its bytes any more.
 * The result has `make(core, p)`, which writes the file, and then `end()`. With `source.whole`, all bytes stay where they are.
 */
function coming(heic, source, p) {
    const kept = new Kept;
    let ptr = 0, at, form, cells, next = 0, made = false;
    function close() {
        heic._share_close();
        heic._free(ptr);
        ptr = 0;
    }
    /** Begins with the bytes that are there. Returns a status. */
    function open() {
        close();
        ptr = heic._malloc(kept.to);
        if (!ptr) return 413;
        kept.copy(0, kept.to, heic.HEAPU8, ptr);
        // If nobody has said how large the file is, its cells can be anywhere.
        at = heic._share_open(ptr, kept.to, Math.max(source.size || MAX_INPUT_BYTES, kept.to), ...boundsOf(p), p.ways ?? 0, source.whole?.length ?? 0) >>> 2;
        const words = (from, to) => heic.HEAPU32.subarray(at + from, at + to), list = [];
        if (heic.HEAPU32[at]) return heic.HEAPU32[at];
        const [left, right, top, bottom, ...rest] = words(16, 24);
        form = rest;
        for (let row = top; row < bottom; row++) for (let i = left; i < right; i++) {
            if (heic._share_cell(row, i)) return 415;
            const [data, sets, size, more, copy] = words(24, 29);
            if (copy) return 415;
            list.push({ i, from: data - ptr, size, sets: [sets, more], ends: i === right - 1 });
        }
        // Everything before this place can go when the cell is done.
        list.reduceRight((before, cell) => { cell.before = before; return Math.min(before, cell.from); }, Infinity);
        cells = list;
        return heic._share_rows(0) === WAITS ? 0 : 415;
    }
    /** Returns a status. */
    function decode({ i, from, size, sets, ends }) {
        const file = heic._malloc(size);
        if (!file) return 413;
        kept.copy(from, from + size, heic.HEAPU8, file);
        const cell = heic._share_decode(file, size, ...sets, ...form);
        heic._free(file);
        if (!cell) return heic.HEAPU32[at];
        const status = heic._share_take(i, cell, heic.HEAPU32[cell >>> 2]);
        heic._free(cell);
        if (status || !ends) return status;
        const more = heic._share_rows(1);
        return more === WAITS ? 0 : more;
    }
    return {
        take(bytes, ended) {
            kept.add(source.whole ? bytes : bytes.slice());
            // As long as no bytes are gone, the usual way can have all of them. It knows other files, too, and what is wrong.
            const fails = status => kept.from ? { status } : { again: source.whole ?? kept.all() };
            if (!cells) {
                const status = open();
                if (status === NOT_HERE && !ended && kept.to < MOST_BEFORE) return;
                if (status) return fails(status);
            }
            for (; next < cells.length; next++) {
                const cell = cells[next];
                if (cell.from + cell.size > kept.to) return ended ? fails(422) : undefined;
                const status = decode(cell);
                if (status) return fails(status);
                kept.drop(cell.before, !source.whole);
            }
            if (!heic._share_fits(kept.to)) return ended ? fails(413) : undefined;
            made = true;
            return { make: (core, p) => still(core, heic, at, p), end: close };
        },
        end() {
            kept.drop(Infinity, !source.whole);
            if (!made) close();
        },
    };
}

/** The same for a photo that is all there. So the module never has all of it in its memory. Returns nothing if this file needs the usual way, also because a row
 * of its cells has more bytes than the file. */
function inParts(heic, bytes, p) {
    const machine = coming(heic, { size: bytes.length, whole: bytes }, p);
    let got;
    for (let at = 0; !got; at += PIECE) got = machine.take(bytes.subarray(at, at + PIECE), at + PIECE >= bytes.length);
    if (got.make) return got;
    machine.end();
}

/** See steps.mjs. */
export const heic = arrival({
    // Each of them takes long, and even a small one has 12 megapixels.
    least: LEAST,
    fits: p => !p.careful,
    needs: () => ["heic"],
    start: ({ heic }, p, source) => coming(heic, source, p),
    whole: inParts,
});
