// The Durable Objects for pictures, as `heavy` and `cache` of serve()
import { exports, waitUntil } from "cloudflare:workers";
import { SURE_BYTES } from "../errors.mjs";
import { convert, KotsubuError } from "../worker.mjs";
import { inLine } from "./line.mjs";

/** If a class can really start. Without the migration, it's only a class that the main module exports. */
const usable = objects => Boolean(objects?.idFromName) && objects.idFromName("a") instanceof Object;
const spread = text => { let n = 0; for (let i = 0; i < text.length; i++) n = Math.imul(n, 31) + text.charCodeAt(i) >>> 0; return n; };
let isolate, said;
const here = inLine(convert);

/**
 * `heavy` and `cache` for serve(). An object works on one picture at a time, so there are several for each data center. The same picture
 * always goes to the same one. Those above 8 MiB have one for themselves, which makes them one by one.
 */
export function cloudflare({ objects, each = 4 } = {}) {
    return {
        async heavy({ key, body, size, options, request, improve }) {
            const all = objects ?? exports.Images;
            if (!usable(all)) throw new KotsubuError("INVALID_OPTIONS", 'Export the class Images from the main module of the Worker, and name it in "migrations" of its configuration.');
            // An object stays where somebody has asked for it first. Without a request, nobody knows where that is, so each isolate has its own ones.
            const place = request ? request.cf?.colo : isolate ??= crypto.randomUUID();
            // Cloudflare promises no cache there, so maybe nobody would see a second file.
            const lasts = improve && !new URL(request.url).hostname.endsWith(".workers.dev");
            const object = all.getByName(`${place} ${size > SURE_BYTES ? "large" : spread(key) % each}`), { code, message, improve: more, ...made } = await object.convert(key, body, options, size, lasts);
            if (code) throw new KotsubuError(code, message);
            return more ? { ...made, improve: () => object.improve(key) } : made;
        },
        cache: { match: key => caches.default.match(key), put: (key, response) => caches.default.put(key, response) },
        after: waitUntil,
    };
}

/** The same, but without an object, this Worker converts pictures itself. That is for everybody who only changes a line and expects that it works. */
export function anywhere(options = {}) {
    const all = cloudflare(options);
    return {
        ...all,
        heavy(job) {
            if (usable(options.objects ?? exports.Images)) return all.heavy(job);
            if (!said) console.warn("[kotsubu] This Worker converts pictures itself. On the free plan of Cloudflare, it has 10 ms of CPU time, and most pictures need more. Then visitors get an error instead. With a Durable Object, this limit doesn't count: https://github.com/cp-20/kotsubu/blob/main/docs/serve.md#cloudflare-workers");
            said = true;
            const { cpuMs, ...others } = job.options;
            return here(job.body, cpuMs === Infinity ? others : job.options, job.size);
        },
    };
}
