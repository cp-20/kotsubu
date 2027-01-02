// What serve.mjs needs on Cloudflare: a Durable Object has 30 s of CPU time for each request, also on the free plan, where a Worker has 10 ms.
import { DurableObject } from "cloudflare:workers";
import { binding } from "./engine/binding.mjs";
import { kept } from "./engine/kept.mjs";
import { later } from "./engine/later.mjs";
import { inLine } from "./engine/line.mjs";
import { clean } from "./engine/clean.mjs";
import { anywhere, large, LATE } from "./engine/objects.mjs";
import { comes } from "./engine/steps.mjs";
import { digest, serve } from "./serve.mjs";
import { convert, metadata } from "./worker.mjs";

export { cloudflare } from "./engine/objects.mjs";

// The first request would also pay for compiling all that it calls. So the whole way runs once while the Worker starts, which costs no request anything.
// Nothing may have content then: a body counts as input and output.
const nothing = { data: null, contentType: "image/webp", tag: "a" };
await serve({ heavy: async () => ({ ...nothing, held: true, improve: async () => nothing }), cache: { match() {}, put() {} } })(
    new Request("https://example.com/?w=1", { headers: { Accept: "image/webp", "If-None-Match": "a" } }),
    { source: () => ({ ok: true, body: {}, headers: new Headers }), widths: [1], dpr: "auto" });

// Several objects can share one thread. None of them may wait for another one, which could end, but they can see when somebody last had work.
let last = 0;
// A Worker ends 30 s after its answer, and has to put the first file into the cache before that if there is no second one.
const PATIENCE = 20_000;
// Sources that wait for their second file, for all objects of this thread together, as they share its 128 MB. Whoever finds no room doesn't wait for it.
const MOST_LATER = 24 << 20, stock = new Set();
const pause = ms => new Promise(done => setTimeout(done, ms)), tagged = async ({ data, contentType }) => ({ data, contentType, tag: await digest(data) });

/** Export this class from the main module, and name it in the migrations of the Worker. */
export class Images extends DurableObject {
    #active = 0;
    #busy = false;
    // The thread is free when nothing has come for a moment. Visitors also come before the next one of these.
    #later = later({ first: convert, most: MOST_LATER, stock, second: async (...picture) => {
        const until = Date.now() + PATIENCE;
        do { await pause(50); if (Date.now() > until) return; } while (this.#active || this.#busy || Date.now() - last < 100);
        this.#busy = true;
        try { return await convert(...picture); } finally { this.#busy = false; }
    } });
    #convert = inLine(this.#later.make, { opens: comes, large });
    // Errors lose their properties on the way, so the code is a part of the result.
    #make = kept(async (...picture) => {
        this.#active++;
        last = Date.now();
        try {
            return await tagged(await this.#convert(...picture));
        } catch (error) {
            return { code: error.code ?? "CODEC_ERROR", message: error.message };
        } finally {
            this.#active--;
            last = Date.now();
        }
    });
    // Until there is a second file, this object has the answer for all. So only one Worker has to put something into the cache, and only once: that takes about half
    // of its time.
    async convert(key, body, options, size, improve, started, asked) {
        if (started) {
            // Whoever has asked wants to know that this object runs. After a while, another one may have the work, but until then, nobody has to wait for the answer.
            const wanted = started().catch(() => false).finally(() => started[Symbol.dispose]?.());
            if (Date.now() - asked > LATE / 2 && !await wanted) { body.cancel?.().catch(() => {}); return; }
        }
        const before = this.#later.find(key);
        if (before) body.cancel?.().catch(() => {});
        const made = before ? await tagged(before.made) : await this.#make(key, body, { key, options, improve }, size), one = before ?? this.#later.find(key);
        return one ? { ...made, held: true, improve: one.mine } : made;
    }
    /** The picture in this request without what the camera has written. As a method with a name, the log of Cloudflare would call it "canceled", also if everything has arrived. */
    async fetch({ body }) {
        const stripped = body && await clean(body);
        return new Response(stripped, { status: stripped ? 200 : 415 });
    }
    async improve(key) {
        const made = await this.#later.improve(key);
        return made && tagged(made);
    }
}

/**
 * An object with the methods of the binding for Cloudflare Images, for code that was written for that: `{ ...env, IMAGES: imagesBinding() }`.
 * With `request`, all visitors of a data center share its objects.
 */
export function imagesBinding({ request, ...options } = {}) {
    const { heavy } = anywhere(options);
    return binding(job => heavy({ ...job, request }), metadata);
}

/** A file of R2 as a Response, for the option source */
export function fromR2(object) {
    if (!object) return null;
    const headers = new Headers({ "Content-Length": object.size });
    object.writeHttpMetadata(headers);
    return new Response(object.body, { headers });
}
