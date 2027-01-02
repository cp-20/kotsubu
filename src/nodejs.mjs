// What serve.mjs needs in Node.js, Bun and Deno: threads, because a conversion would stop all other requests, and an answer for node:http
import { availableParallelism } from "node:os";
import { Readable } from "node:stream";
import { pipeline } from "node:stream/promises";
import { Worker } from "node:worker_threads";
import { kept } from "./serve/kept.mjs";
import { later, smallest } from "./serve/later.mjs";
import { Source } from "./engine/input.mjs";
import { inLine } from "./serve/line.mjs";
import { opening, stepsOf } from "./engine/steps.mjs";
import { functions, team } from "./providers/threads/team.mjs";
import { website as pictures } from "./serve/website.mjs";
import { MOST_COMING_BYTES } from "./errors.mjs";
import { memory } from "./serve.mjs";
import all from "./parts/node/all.mjs";

export { KotsubuError, MAX_INPUT_BYTES } from "./errors.mjs";
export { folder } from "./providers/node/folder.mjs";
export { accepted } from "./engine/accept.mjs";

/** How many bytes of sources may wait for their second conversion */
const MOST_LATER = 64 << 20;
/** How many bytes of sources may be in memory for each thread. That is enough for the next ones to be there when it's free. */
const MOST_READ = 16 << 20;

// Large sources begin to become pictures while they come.
const comes = opening(stepsOf(all));

// The threads don't keep the process alive when nobody waits for them. They need none of the options of the process: each of them would load what --import names, and
// with --input-type they wouldn't start at all.
function start({ message, gone }) {
    const worker = new Worker(new URL("./providers/node/thread.mjs", import.meta.url), { execArgv: [] });
    worker.on("message", message).on("error", gone).on("exit", gone);
    return { send: (...all) => worker.postMessage(...all), hold: busy => busy ? worker.ref() : worker.unref(), end: () => worker.terminate() };
}

/**
 * `heavy` for serve(): each thread works on one picture at a time. What nobody waits for takes at most half of them, and only those that no visitor needs.
 */
export function threads(count = Math.max(1, availableParallelism() - 1)) {
    let active = 0;
    const work = team(start, count, { visitors: () => active }), first = (input, options) => input instanceof Source ? work.arriving({ options }, input) : work({ input, options });
    const { make, find, improve: better } = later({ first, second: (input, options) => work({ input, options }, { late: true }), most: MOST_LATER }), once = kept(inLine(make, { most: count * MOST_READ, opens: comes }));
    const alone = inLine((input, options) => work({ input, options: smallest(options) }, { late: true }));
    return Object.assign(async ({ key, body, size, options, improve, late }) => {
        if (late) return await alone(body, options, size);
        active++;
        try {
            const made = await once(key, body, { key, options, improve }, size), one = find(key);
            return one ? { ...one.made, ...one.mine && { improve: () => better(key) } } : made;
        } finally {
            active--;
            work.next();
        }
    }, { most: MOST_COMING_BYTES });
}

/** The same functions as in the other entry points, but the thread that calls them stays free. */
export const { convert, optimize, metadata, placeholder, warmUp } = functions(start, availableParallelism, 10_000, comes);

/** A whole website with smaller pictures at the same addresses. `site` is a function from a Request to a Response. */
export function website(site, { heavy = threads(), cache = memory(), store, ...options } = {}) {
    const answer = pictures({ heavy, cache, store }, options);
    return request => answer(request, async asked => await site(asked));
}

/** A function for http.createServer() that answers as `handler` does, which gets a Request and gives a Response. */
export const listener = handler => async (incoming, outgoing) => {
    try {
        const headers = Object.entries(incoming.headers).flatMap(([name, value]) => [value].flat().map(one => [name, one])).filter(([name]) => !name.startsWith(":"));
        const response = await handler(new Request(new URL(incoming.url, `http://${incoming.headers.host ?? "localhost"}`), { method: incoming.method, headers }));
        outgoing.writeHead(response.status, Object.fromEntries(response.headers));
        if (response.body) await pipeline(Readable.fromWeb(response.body), outgoing); else outgoing.end();
    } catch {
        if (!outgoing.headersSent) outgoing.writeHead(500);
        outgoing.end();
    }
};
