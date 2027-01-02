// A HEIC photo consists of cells that don't need each other. So several threads can decode them, and one of these makes the picture smaller. Or a single
// thread begins with the first cells while the others are still on their way. The picture gets the same numbers as when somebody decodes all cells at once, so
// the file is the same, too. See JoinedStill in native/avif-reader.h.
import { MAX_INPUT_BYTES } from "../errors.mjs";
import { PIECE } from "./arriving.mjs";
import { boundsOf } from "./options.mjs";
import { still } from "./render.mjs";

// A status: the next row of cells has to come first,
const WAITS = 102;
// or more bytes of the file.
const NOT_HERE = 103;
// An instance stays for the next photo unless it has more memory.
const MOST_KEPT = 16 << 20;

/**
 * What a thread does for its own photos and for those of others. `make` makes instances of the module for HEIC files, maybe later. `crew(cell)` lets some thread
 * `decode` a cell.
 */
export function sharing(make, crew) {
    let own;
    async function open() {
        let heic;
        while (!(heic = own ?? make()) || heic instanceof Promise) await heic;
        return own = heic;
    }
    /** All of a cell in one piece, or nothing if something is wrong */
    async function decode({ file, size, form }) {
        const heic = await open(), sets = file.length - size;
        // After an exception, nobody uses an instance again. Then share() gives up, too.
        own = undefined;
        const ptr = heic._malloc(file.length);
        if (ptr) heic.HEAPU8.set(file, ptr);
        // Gone at once, and not when the garbage collector finds it
        file.buffer.transfer?.(0);
        const at = ptr && heic._share_decode(ptr, size, ptr + size, sets, ...form), cell = at ? heic.HEAPU8.slice(at, at + heic.HEAPU32[at >>> 2]) : undefined;
        heic._free(at);
        heic._free(ptr);
        own = heic;
        return cell;
    }
    /** Calls `use` with the pixels of the smaller picture. Gives nothing if this is another kind of file, or if anything goes wrong: the usual way knows what to do. */
    async function share(bytes, p, use) {
        const heic = await open(), ptr = heic._malloc(bytes.length);
        if (!ptr) return;
        try {
            heic.HEAPU8.set(bytes, ptr);
            const at = heic._share_open(ptr, bytes.length, bytes.length, ...boundsOf(p), p.ways ?? 0, 0) >>> 2, words = (from, to) => heic.HEAPU32.subarray(at + from, at + to);
            if (heic.HEAPU32[at]) return;
            const [left, right, top, bottom, ...form] = words(16, 24), rows = [];
            for (let row = top; row < bottom; row++) {
                const cells = [];
                for (let i = left; i < right; i++) {
                    if (heic._share_cell(row, i)) return;
                    const [data, sets, size, more] = words(24, 28), file = new Uint8Array(size + more);
                    file.set(heic.HEAPU8.subarray(data, data + size));
                    file.set(heic.HEAPU8.subarray(sets, sets + more), size);
                    cells.push({ file, size, form });
                }
                rows.push(cells);
            }
            const work = rows.map(cells => Promise.all(cells.map(crew)));
            let status = heic._share_rows(0);
            for (const row of work) {
                for (const [i, cell] of (await row).entries()) {
                    const to = cell && own === heic && heic._malloc(cell.length);
                    if (!to) return;
                    heic.HEAPU8.set(cell, to);
                    const wrong = heic._share_take(left + i, to, cell.length);
                    heic._free(to);
                    cell.buffer.transfer?.(0);
                    if (wrong) return;
                }
                status = heic._share_rows(1);
                if (status !== WAITS) break;
            }
            return status ? undefined : await use(heic, at);
        } finally {
            if (own === heic) {
                heic._share_close();
                heic._free(ptr);
                if (heic.HEAPU8.byteLength > MOST_KEPT) own = undefined;
            }
        }
    }
    return { decode, share };
}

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
export function coming(heic, source, p) {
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
export function inParts(heic, bytes, p) {
    const machine = coming(heic, { size: bytes.length, whole: bytes }, p);
    let got;
    for (let at = 0; !got; at += PIECE) got = machine.take(bytes.subarray(at, at + PIECE), at + PIECE >= bytes.length);
    if (got.make) return got;
    machine.end();
}
