// What serve.mjs needs on Cloudflare: a Durable Object has 30 s of CPU time for each request, also on the free plan, where a Worker has 10 ms.
import { DurableObject, exports, waitUntil } from "cloudflare:workers";
import { kept } from "./engine/kept.mjs";
import { inLine } from "./engine/line.mjs";
import { SURE_BYTES } from "./errors.mjs";
import { digest, serve } from "./serve.mjs";
import { convert, KotsubuError } from "./worker.mjs";

// The first request would also pay for compiling all that it calls. So the whole way runs once while the Worker starts, which costs no request anything.
// Nothing may have content then: a body counts as input and output.
await serve({ heavy: async () => ({ data: null, contentType: "image/webp", tag: "a" }), cache: { match() {}, put() {} } })(
    new Request("https://example.com/?w=1", { headers: { Accept: "image/webp", "If-None-Match": "a" } }),
    { source: () => ({ ok: true, body: {}, headers: new Headers }), widths: [1], dpr: "auto" });

/** Export this class from the main module, and name it in the migrations of the Worker. */
export class Images extends DurableObject {
    // Errors lose their properties on the way, so the code is a part of the result.
    #convert = inLine(convert);
    #make = kept(async (...picture) => {
        try {
            const { data, contentType } = await this.#convert(...picture);
            return { data, contentType, tag: await digest(data) };
        } catch (error) {
            return { code: error.code ?? "CODEC_ERROR", message: error.message };
        }
    });
    convert(key, ...picture) { return this.#make(key, ...picture); }
}

const spread = text => { let n = 0; for (let i = 0; i < text.length; i++) n = Math.imul(n, 31) + text.charCodeAt(i) >>> 0; return n; };

/**
 * `heavy` and `cache` for serve(). An object works on one picture at a time, so there are several for each data center. The same picture
 * always goes to the same one. Those above 8 MiB have one for themselves, which makes them one by one. There is time for smaller files, so
 * `effort` is "small" unless somebody says something else.
 */
export function cloudflare({ objects, each = 4 } = {}) {
    return {
        async heavy({ key, body, size, options, request }) {
            const all = objects ?? exports.Images;
            // Without the migration, it's only a class that nobody can start.
            if (!all?.idFromName || !(all.idFromName(key) instanceof Object)) throw new KotsubuError("INVALID_OPTIONS", 'Export the class Images from the main module of the Worker, and name it in "migrations" of its configuration.');
            const { code, message, ...made } = await all.getByName(`${request.cf?.colo} ${size > SURE_BYTES ? "large" : spread(key) % each}`).convert(key, body, { effort: "small", ...options }, size);
            if (code) throw new KotsubuError(code, message);
            return made;
        },
        cache: {
            match: key => caches.default.match(key),
            put(key, response) { waitUntil(caches.default.put(key, response).catch(() => {})); },
        },
    };
}

/** A file of R2 as a Response, for the option source */
export function fromR2(object) {
    if (!object) return null;
    const headers = new Headers({ "Content-Length": object.size });
    object.writeHttpMetadata(headers);
    return new Response(object.body, { headers });
}
