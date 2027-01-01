import { readInput } from "./input.mjs";

/**
 * `work` with the bytes of a body. One file above 8 MiB can need most of the 128 MB that Cloudflare gives, so only one of them is read and converted at a time.
 * The others wait before anybody reads them. Smaller files don't wait for anything.
 */
export function inLine(work) {
    const waiting = [];
    let busy = false;
    const turn = () => new Promise(ready => { waiting.push(ready); next(); });
    function next() {
        if (busy || !waiting.length) return;
        busy = true;
        waiting.shift()();
    }
    return async (body, options, size) => {
        let mine = false, bytes;
        try {
            bytes = await readInput(body, { size, turn: () => { mine = true; return turn(); } });
            return await work(bytes, options);
        } finally {
            if (mine) {
                // Gone at once, and not when the garbage collector finds it: the next one comes right now.
                bytes?.buffer.transfer(0);
                busy = false;
                next();
            }
        }
    };
}
