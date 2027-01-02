// What serve.mjs needs in Node.js, Bun and Deno: threads, because a conversion would stop all other requests, and an answer for node:http
import { availableParallelism } from "node:os";
import { Readable } from "node:stream";
import { pipeline } from "node:stream/promises";
import { Worker } from "node:worker_threads";
import { kept } from "./engine/kept.mjs";
import { later } from "./engine/later.mjs";
import { inLine } from "./engine/line.mjs";
import { KotsubuError } from "./errors.mjs";

/** How many bytes of sources may wait for their second conversion */
const MOST_LATER = 64 << 20;
/** How many bytes of sources may be in memory for each thread. That is enough for the next ones to be there when it's free. */
const MOST_READ = 16 << 20;

/**
 * `heavy` for serve(): each thread works on one picture at a time. They start when somebody needs them, and don't keep the process alive. What nobody waits
 * for takes at most half of them, and only those that no visitor needs.
 */
export function threads(count = Math.max(1, availableParallelism() - 1)) {
    const all = [], waiting = [], rest = [], most = Math.max(1, count >> 1);
    let active = 0, resting = 0;
    function next() {
        const late = !waiting.length;
        if (late && (!rest.length || resting >= most || active + resting >= count)) return;
        let own = all.find(thread => !thread.job);
        if (!own && all.length < count) {
            own = { worker: new Worker(new URL("./engine/thread.mjs", import.meta.url)) };
            all.push(own);
            own.worker.on("message", ({ code, message, ...made }) => end(own, job => code ? job.reject(new KotsubuError(code, message)) : job.resolve(made)));
            const gone = error => { const at = all.indexOf(own); if (at >= 0) all.splice(at, 1); end(own, job => job.reject(new KotsubuError("CODEC_ERROR", "The thread has ended.", { cause: error }))); };
            own.worker.on("error", gone).on("exit", gone);
        }
        if (!own) return;
        const { body, options, ...job } = (late ? rest : waiting).shift();
        own.job = { ...job, late };
        if (late) resting++; else own.worker.ref();
        own.worker.postMessage({ body, options });
        next();
    }
    function end(own, finish) {
        const { job } = own;
        own.job = undefined;
        own.worker.unref();
        if (job?.late) resting--;
        if (job) finish(job);
        next();
    }
    const work = list => (body, options) => new Promise((resolve, reject) => { list.push({ body, options, resolve, reject }); next(); });
    const { make, find, improve: better } = later({ first: work(waiting), second: work(rest), most: MOST_LATER }), once = kept(inLine(make, { most: count * MOST_READ }));
    return async ({ key, body, size, options, improve }) => {
        active++;
        try {
            const made = await once(key, body, { key, options, improve }, size), one = find(key);
            return one ? { ...one.made, ...one.mine && { improve: () => better(key) } } : made;
        } finally {
            active--;
            next();
        }
    };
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
