import { SURE_BYTES } from "../errors.mjs";
import { counted, gone, readInput } from "../engine/input.mjs";

// Even a small file gets a buffer of this size, see input.mjs.
const LEAST = 512 << 10;
// A connection can hang for ever. If nothing has moved for so long, the next one doesn't wait for it any more.
const PATIENCE = 10_000;
// Nobody has the turn for longer, also if it never comes back.
const LONGEST = 30_000;
// So many bytes of sources may be in one thread, which has 128 MB on Cloudflare, with those that wait for a second file. With 40 MiB, a page with 30 photos and GIF files in one thread is hardly
// ready sooner. Mostly, each object has a thread of its own there. One alone reads at most 16 MiB, and only comes so far with sources that wait for a second file, see cloudflare.mjs.
const MOST_TOGETHER = 32 << 20;

/**
 * `work` with the bytes of a body. Conversions come one after another, but bodies come all at once, and 30 photos of phones have 120 MB. So files that are read or
 * converted have at most `most` bytes together, by what they say, and the others wait before anybody reads them. Who doesn't say a size counts as 8 MiB.
 * One file above 8 MiB can need most of the 128 MB that Cloudflare gives, so only one of them is there at a time, next to the others. So is one that is
 * larger than it says. All with the same `large` wait for each other, and have at most 32 MiB of other files together. `large.besides` says how many bytes somebody keeps next to them. With `opens`, `work` can also get a Source, see readInput(), and those don't wait here.
 */
export function inLine(work, { most = 2 * SURE_BYTES, opens, large = {} } = {}) {
    const waiting = [], line = [], reads = large.reads ??= new Set;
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
    const enter = () => { const one = line.shift(); room -= one.size; one.until = Date.now() + LONGEST; reads.add(one); reads.moved = Date.now(); one.ready(); };
    // Together with the other objects of this thread. One that has ended never takes its sources out.
    function fits(size) {
        let all = 0;
        for (const one of reads) if (one.until < Date.now()) reads.delete(one); else all += one.size;
        return !all || all + size + (large.besides?.() ?? 0) <= MOST_TOGETHER;
    }
    // Nobody overtakes, so everybody gets in. Whoever waits for a turn has room already, and whoever has the turn waits for nothing.
    function move() {
        clearTimeout(timer);
        while (line.length && line[0].size <= room && fits(line[0].size)) enter();
        if (!line.length) return;
        // Another object doesn't say when it has room again.
        if (line[0].size <= room) timer = setTimeout(() => { if (Date.now() - reads.moved >= PATIENCE) enter(); move(); }, 20);
        else timer = setTimeout(() => { enter(); move(); }, PATIENCE);
    }
    return (body, options, size) => counted(async () => {
        const needs = size > SURE_BYTES ? 0 : size > 0 ? Math.min(Math.max(size, LEAST), most) : Math.min(SURE_BYTES, most);
        const one = { size: needs };
        let mine = false, bytes;
        if (needs) await new Promise(ready => { line.push(Object.assign(one, { ready })); move(); });
        try {
            bytes = await readInput(body, { size, opens, turn: () => { mine = true; return turn(); } });
            return await work(bytes, options);
        } finally {
            // Gone at once, and not when the garbage collector finds it: the next one comes right now. Bytes that came without a stream belong to somebody else.
            if (body.getReader) bytes?.drop ? bytes.drop() : gone(bytes);
            if (mine) {
                busy = false;
                if (large.turn === own) large.turn = undefined;
                next();
            }
            reads.delete(one);
            room += needs;
            reads.moved = Date.now();
            move();
        }
    });
}
