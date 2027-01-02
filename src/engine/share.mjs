// A HEIC photo consists of cells that don't need each other. So several threads can decode them, and one of these makes the picture smaller. The picture
// gets the same numbers as when somebody decodes all cells at once, so the file is the same, too. See JoinedStill in native/avif-reader.h. arriving-heic.mjs does the
// same with one thread, while the photo is still on its way.
import { boundsOf } from "./options.mjs";

/** A status: the next row of cells has to come first. */
export const WAITS = 102;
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
