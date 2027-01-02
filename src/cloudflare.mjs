// What serve.mjs needs on Cloudflare: a Durable Object has 30 s of CPU time for each request, also on the free plan, where a Worker has 10 ms.
import { DurableObject, exports, waitUntil } from "cloudflare:workers";
import { kept } from "./engine/kept.mjs";
import { later } from "./engine/later.mjs";
import { inLine } from "./engine/line.mjs";
import { SURE_BYTES } from "./errors.mjs";
import { digest, serve } from "./serve.mjs";
import { convert, KotsubuError } from "./worker.mjs";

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
    #convert = inLine(this.#later.make);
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
    async convert(key, body, options, size, improve) {
        const before = this.#later.find(key);
        if (before) body.cancel?.().catch(() => {});
        const made = before ? await tagged(before.made) : await this.#make(key, body, { key, options, improve }, size), one = before ?? this.#later.find(key);
        return one ? { ...made, held: true, improve: one.mine } : made;
    }
    async improve(key) {
        const made = await this.#later.improve(key);
        return made && tagged(made);
    }
}

const spread = text => { let n = 0; for (let i = 0; i < text.length; i++) n = Math.imul(n, 31) + text.charCodeAt(i) >>> 0; return n; };

/**
 * `heavy` and `cache` for serve(). An object works on one picture at a time, so there are several for each data center. The same picture
 * always goes to the same one. Those above 8 MiB have one for themselves, which makes them one by one.
 */
export function cloudflare({ objects, each = 4 } = {}) {
    return {
        async heavy({ key, body, size, options, request, improve }) {
            const all = objects ?? exports.Images;
            // Without the migration, it's only a class that nobody can start.
            if (!all?.idFromName || !(all.idFromName(key) instanceof Object)) throw new KotsubuError("INVALID_OPTIONS", 'Export the class Images from the main module of the Worker, and name it in "migrations" of its configuration.');
            // Nothing stays in the cache there, so nobody would see a second file.
            const lasts = improve && !new URL(request.url).hostname.endsWith(".workers.dev");
            const object = all.getByName(`${request.cf?.colo} ${size > SURE_BYTES ? "large" : spread(key) % each}`), { code, message, improve: more, ...made } = await object.convert(key, body, options, size, lasts);
            if (code) throw new KotsubuError(code, message);
            return more ? { ...made, improve: () => object.improve(key) } : made;
        },
        cache: { match: key => caches.default.match(key), put: (key, response) => caches.default.put(key, response) },
        after: waitUntil,
    };
}

/** A file of R2 as a Response, for the option source */
export function fromR2(object) {
    if (!object) return null;
    const headers = new Headers({ "Content-Length": object.size });
    object.writeHttpMetadata(headers);
    return new Response(object.body, { headers });
}
