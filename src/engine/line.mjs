import { SURE_BYTES } from "../errors.mjs";
import { counted, readInput } from "./input.mjs";

// Even a small file gets a buffer of this size, see input.mjs.
const LEAST = 512 << 10;
// A connection can hang for ever. If nothing has moved for so long, the next one doesn't wait for it any more.
const PATIENCE = 10_000;
// Nobody has the turn for longer, also if it never comes back.
const LONGEST = 30_000;

/**
 * `work` with the bytes of a body. Conversions come one after another, but bodies come all at once, and 30 photos of phones have 120 MB. So files that are read or
 * converted have at most `most` bytes together, by what they say, and the others wait before anybody reads them. Who doesn't say a size counts as 8 MiB.
 * One file above 8 MiB can need most of the 128 MB that Cloudflare gives, so only one of them is there at a time, next to the others. So is one that is
 * larger than it says. All with the same `large` wait for each other. With `opens`, `work` can also get an Arriving, see readInput(), and those don't wait here.
 */
export function inLine(work, { most = 2 * SURE_BYTES, opens, large = {} } = {}) {
    const waiting = [], line = [];
    let busy = false, room = most, own, timer;
    async function turn() {
        await new Promise(ready => { waiting.push(ready); next(); });
        // The others can belong to another object of Cloudflare, which could end, and nobody can wait for a promise of that one.
        while (large.turn?.until > Date.now()) await new Promise(again => setTimeout(again, 20));
        own = large.turn = { until: Date.now() + LONGEST };
    }
    function next() {
        if (busy || !waiting.length) return;
        busy = true;
        waiting.shift()();
    }
    const enter = () => { const { size, ready } = line.shift(); room -= size; ready(); };
    // Nobody overtakes, so everybody gets in. Whoever waits for a turn has room already, and whoever has the turn waits for nothing.
    function move() {
        clearTimeout(timer);
        while (line.length && line[0].size <= room) enter();
        if (line.length) timer = setTimeout(() => { enter(); move(); }, PATIENCE);
    }
    return (body, options, size) => counted(async () => {
        const needs = size > SURE_BYTES ? 0 : size > 0 ? Math.min(Math.max(size, LEAST), most) : Math.min(SURE_BYTES, most);
        let mine = false, bytes;
        if (needs) await new Promise(ready => { line.push({ size: needs, ready }); move(); });
        try {
            bytes = await readInput(body, { size, opens, turn: () => { mine = true; return turn(); } });
            return await work(bytes, options);
        } finally {
            // Gone at once, and not when the garbage collector finds it: the next one comes right now. Bytes that came without a stream belong to somebody else.
            if (body.getReader) bytes?.drop ? bytes.drop() : bytes?.buffer.transfer(0);
            if (mine) {
                busy = false;
                if (large.turn === own) large.turn = undefined;
                next();
            }
            room += needs;
            move();
        }
    });
}
