// What serve.mjs needs on Cloudflare: a Durable Object has 30 s of CPU time for each request, also on the free plan, where a Worker has 10 ms.
import { DurableObject, WorkerEntrypoint } from "cloudflare:workers";
import { binding } from "./frameworks/binding.mjs";
import { kept } from "./serve/kept.mjs";
import { held, later, smallest } from "./serve/later.mjs";
import { inLine } from "./serve/line.mjs";
import { clean } from "./engine/clean.mjs";
import { anywhere, comes, large, LATE } from "./providers/cloudflare/objects.mjs";
import { Disk } from "./providers/cloudflare/disk.mjs";
import { behind } from "./providers/cloudflare/near.mjs";
import { quiet } from "./serve/quiet.mjs";
import { website as pictures } from "./serve/website.mjs";
import { digest, serve } from "./serve.mjs";
import { convert, metadata } from "./worker.mjs";

export { cloudflare } from "./providers/cloudflare/objects.mjs";

// The first request would also pay for compiling all that it calls. So the whole way runs once while the Worker starts, which costs no request anything.
// Nothing may have content then: a body counts as input and output.
const nothing = { data: null, contentType: "image/webp", tag: "a" };
const { setTimeout } = globalThis, old = { arrayBuffer: async () => null, headers: new Headers({ "X-Kotsubu-Source": "{}", "X-Kotsubu-Made": "1", "Cache-Control": "max-age=1, stale-while-revalidate=9999999999" }) };
// There are no timers yet, and nobody needs one here.
globalThis.setTimeout = () => {};
// Once without a file, and once with one whose time is over
for (const kept of [undefined, old]) {
    const works = [];
    await serve({ heavy: async () => ({ ...nothing, held: true, improve: async () => nothing }), cache: { match() {}, put() {} }, store: { async match() { return kept; }, async put() {}, async delete() {} }, after: work => { works.push(work); } })(
        new Request("https://example.com/?w=1", { headers: { Accept: "image/webp", "If-None-Match": "a" } }),
        { source: () => ({ ok: true, body: {}, headers: new Headers }), widths: [1], dpr: "auto" });
    await Promise.all(works);
}
globalThis.setTimeout = setTimeout;

// For all objects of this thread together. With a shorter rest, somebody who scrolls waits for second files between two pictures. With 2 s, there is still so much to do
// when the next page comes that more visitors wait, and fewer pictures get a second file in time. A Worker ends 30 s after its answer, and has to put the first file into the cache before that if there is no second one.
const { visit, spare } = quiet({ rest: 500, patience: 20_000 });
// Sources that wait for their second file, for all objects of this thread together, as they share its 128 MB. Whoever finds no room doesn't wait for it.
const MOST_LATER = 24 << 20, stock = new Set();
// One that is still coming has the same bytes as its picture, which counts already.
large.besides = () => held([...stock].filter(one => one.size === undefined));
/** A name as a number that JavaScript and SQLite both have */
const place = async name => parseInt((await digest(new TextEncoder().encode(name))).slice(0, 13), 16);
const tagged = async ({ data, contentType, unfinished }) => ({ data, contentType, tag: await digest(data), ...unfinished && { unfinished } });

/** Export this class from the main module, and name it in the migrations of the Worker. */
export class Images extends DurableObject {
    #results = new Map();
    #files;
    get #disk() { return this.#files ??= new Disk(this.ctx.storage.sql); }
    #later = later({ first: convert, most: MOST_LATER, stock, second: (...picture) => spare(() => convert(...picture)) });
    #convert = inLine(this.#later.make, { opens: comes, large });
    #alone = inLine((source, options) => convert(source, smallest(options)), { opens: comes, large });
    // Errors lose their properties on the way, so the code is a part of the result.
    #make = kept(async (...picture) => {
        try {
            return await visit(async () => await tagged(await this.#convert(...picture)));
        } catch (error) {
            return { code: error.code ?? "CODEC_ERROR", message: error.message };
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
        const stripped = body && await visit(() => clean(body));
        return new Response(stripped, { status: stripped ? 200 : 415 });
    }
    /** A result, for a moment, until Workers Cache has it */
    keep(id, data, headers) {
        this.#results.set(id, { data, headers });
        setTimeout(() => this.#results.delete(id), 10_000);
    }
    kept(id) { return this.#results.get(id); }
    /** Files that stay, for the option `store` of serve() */
    async read(name) { return this.#disk.read(await place(name), name); }
    async write(name, data, headers, limits) { return this.#disk.write(await place(name), name, data, headers, limits); }
    async erase(name) { this.#disk.erase(await place(name)); }
    /** There will be a picture soon. Nothing more than the start of this object has to happen. */
    soon() {}
    async improve(key) {
        const made = await this.#later.improve(key);
        return made && tagged(made);
    }
    /** The smallest file, for a cache that only has the first one. Nobody reads the source before there is time for it, and without time, there is nothing. */
    async renew(body, options, size) {
        let begun;
        try {
            const made = await spare(() => { begun = true; return this.#alone(body, options, size); });
            return made && await tagged(made);
        } catch (error) {
            return { code: error.code ?? "CODEC_ERROR", message: error.message };
        } finally { if (!begun) body.cancel?.().catch(() => {}); }
    }
}

/** Also export this class, and turn Workers Cache on for it. Then data centers near each other share their results. */
export class Pictures extends WorkerEntrypoint {
    fetch(request) { return behind(request); }
}

/**
 * An object with the methods of the binding for Cloudflare Images, for code that was written for that: `{ ...env, IMAGES: imagesBinding() }`.
 * With `request`, all visitors of a data center share its objects.
 */
export function imagesBinding({ request, ...options } = {}) {
    const { heavy } = anywhere(options);
    return binding(job => heavy({ ...job, request }), metadata);
}

/**
 * A whole website with smaller pictures at the same addresses. `site` is a Worker. Without it, that is what this one has as static files, or else what is behind its address.
 */
export function website(site, { objects, each, animations, store, ...options } = {}) {
    const answer = pictures(anywhere({ objects, each, animations, store }), options);
    return { ...site, fetch: (request, env, context) => answer(request, async asked => await (site?.fetch ? site.fetch(asked, env, context) : env?.ASSETS ? env.ASSETS.fetch(asked) : fetch(asked))) };
}

/** A file of R2 as a Response, for the option source */
export function fromR2(object) {
    if (!object) return null;
    const headers = new Headers({ "Content-Length": object.size, ...object.httpEtag && { ETag: object.httpEtag } });
    object.writeHttpMetadata(headers);
    return new Response(object.body, { headers });
}
