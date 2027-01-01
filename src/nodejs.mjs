// What serve.mjs needs in Node.js, Bun and Deno: threads, because a conversion would stop all other requests, and an answer for node:http
import { availableParallelism } from "node:os";
import { Readable } from "node:stream";
import { pipeline } from "node:stream/promises";
import { Worker } from "node:worker_threads";
import { readInput } from "./engine/input.mjs";
import { kept } from "./engine/kept.mjs";
import { KotsubuError } from "./errors.mjs";

/** `heavy` for serve(): each thread works on one picture at a time. They start when somebody needs them, and don't keep the process alive. */
export function threads(count = Math.max(1, availableParallelism() - 1)) {
    const all = [], waiting = [];
    function next() {
        if (!waiting.length) return;
        let own = all.find(thread => !thread.job);
        if (!own && all.length < count) {
            own = { worker: new Worker(new URL("./engine/thread.mjs", import.meta.url)) };
            all.push(own);
            own.worker.on("message", ({ code, message, ...made }) => end(own, job => code ? job.reject(new KotsubuError(code, message)) : job.resolve(made)));
            const gone = error => { const at = all.indexOf(own); if (at >= 0) all.splice(at, 1); end(own, job => job.reject(new KotsubuError("CODEC_ERROR", "The thread has ended.", { cause: error }))); };
            own.worker.on("error", gone).on("exit", gone);
        }
        if (!own) return;
        const { body, options, ...job } = waiting.shift();
        own.job = job;
        own.worker.ref();
        own.worker.postMessage({ body, options });
    }
    function end(own, finish) {
        const { job } = own;
        own.job = undefined;
        own.worker.unref();
        if (job) finish(job);
        next();
    }
    const make = kept(async (body, options) => {
        const bytes = await readInput(body);
        return new Promise((resolve, reject) => { waiting.push({ body: bytes, options, resolve, reject }); next(); });
    });
    return ({ key, body, options }) => make(key, body, options);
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
