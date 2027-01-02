// What serve.mjs needs in Node.js, Bun and Deno: threads, because a conversion would stop all other requests, and an answer for node:http
import { availableParallelism } from "node:os";
import { Readable } from "node:stream";
import { pipeline } from "node:stream/promises";
import { Worker } from "node:worker_threads";
import { kept } from "./engine/kept.mjs";
import { later } from "./engine/later.mjs";
import { inLine } from "./engine/line.mjs";
import { functions, team } from "./engine/team.mjs";

export { KotsubuError, MAX_INPUT_BYTES } from "./errors.mjs";
export { accepted } from "./engine/accept.mjs";

/** How many bytes of sources may wait for their second conversion */
const MOST_LATER = 64 << 20;
/** How many bytes of sources may be in memory for each thread. That is enough for the next ones to be there when it's free. */
const MOST_READ = 16 << 20;

// The threads don't keep the process alive when nobody waits for them. They need none of the options of the process: each of them would load what --import names, and
// with --input-type they wouldn't start at all.
function start({ message, gone }) {
    const worker = new Worker(new URL("./engine/thread.mjs", import.meta.url), { execArgv: [] });
    worker.on("message", message).on("error", gone).on("exit", gone);
    return { send: (...all) => worker.postMessage(...all), hold: busy => busy ? worker.ref() : worker.unref(), end: () => worker.terminate() };
}

/**
 * `heavy` for serve(): each thread works on one picture at a time. What nobody waits for takes at most half of them, and only those that no visitor needs. Those without
 * work help with the photos of others, see share.mjs.
 */
export function threads(count = Math.max(1, availableParallelism() - 1)) {
    let active = 0;
    const work = team(start, count, { visitors: () => active }), first = (input, options) => work({ input, options });
    const { make, find, improve: better } = later({ first, second: (input, options) => work({ input, options }, { late: true }), most: MOST_LATER }), once = kept(inLine(make, { most: count * MOST_READ }));
    return async ({ key, body, size, options, improve }) => {
        active++;
        try {
            const made = await once(key, body, { key, options, improve }, size), one = find(key);
            return one ? { ...one.made, ...one.mine && { improve: () => better(key) } } : made;
        } finally {
            active--;
            work.next();
        }
    };
}

/** The same functions as in the other entry points, but the thread that calls them stays free, and photos of iPhones take a third of the time. */
export const { convert, optimize, metadata, placeholder, warmUp } = functions(start, availableParallelism, 10_000);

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
