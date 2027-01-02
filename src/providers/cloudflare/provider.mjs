// Cloudflare as a provider: Durable Objects do the work, because they have 30 s of CPU time for each request, also on the free plan, where a Worker has 10 ms
import { env, exports, waitUntil } from "cloudflare:workers";
import { clean } from "../../engine/clean.mjs";
import { long } from "../../engine/long.mjs";
import { KotsubuError, SURE_BYTES } from "../../errors.mjs";
import { quickly } from "../../serve/here.mjs";
import { check } from "../../serve/known.mjs";
import { AGAIN } from "../../serve/notes.mjs";
import { twice } from "../seconds.mjs";
import { nearby, ready, share } from "./near.mjs";

/** If a class can really start. Without the migration, it's only a class that the main module exports. */
const works = new WeakSet;
const usable = objects => {
    if (!objects?.idFromName) return false;
    if (!works.has(objects) && objects.idFromName("a") instanceof Object) works.add(objects);
    return works.has(objects);
};
const spread = text => { let n = 0; for (let i = 0; i < text.length; i++) n = Math.imul(n, 31) + text.charCodeAt(i) >>> 0; return n; };
let isolate, said;
const unwanted = new Error("Another object has made this picture.");
/** An object that has run before answers at once, and most others start within half a second. After so many ms, another one gets the same work. */
export const LATE = 700;
/** Originals with so many bytes take less than 1 ms of the Worker. */
const SMALL = 256 << 10;
/** An object that has answered in the last so many ms still runs, so nobody has to watch its start. */
const AWAKE = 30_000;
/** Right after an upload, Cloudflare can't start some objects at all. If somebody asks the same one again, it fails again. So others get the work for so many ms. */
const BROKEN = 10_000;
/** So many objects each data center has, and so many for animations. These need seconds, so no photo waits for them. */
const USUAL = 4, ANIMATIONS = 16;
/** Each object has another one next to it, which makes the second files. Nothing stops a conversion, and it can take more than a second, so no visitor may wait for one of these. */
const quiet = name => `${name} later`;
/** What one object may keep, and how many rows it may write in a day. Most files have less than 100 KB, and each needs two rows. */
const LIMITS = { bytes: 256 << 20, rows: 2000 };

/** An object works on one picture at a time. The same picture always goes to the same one, so nobody makes it twice. */
function objects(all) {
    const object = name => all().getByName(name);
    const heard = {}, failed = {};
    /** An object stays where somebody has asked for it first. Without a request, nobody knows where that is, so each isolate has its own ones. */
    const place = request => request ? request.cf?.colo : isolate ??= crypto.randomUUID();
    const result = made => { if (made?.code) throw new KotsubuError(made.code, made.message); return made; };

    /** Some objects need many seconds to start. Then the next one gets the picture, too, and whoever starts first makes it, except for files above 8 MiB, which would come twice. */
    async function first({ key, options, formats, request, open }) {
        const opening = open(), name = `${place(request)} ${spread(key) % USUAL}`;
        opening.catch(() => {});
        // An object needs a while to start, and the source a while to come. So both happen at the same time. Nobody knows yet if it's a large animation,
        // which then gets another object, except for the names of GIF files.
        if (!/\.gif(?:\?|$)/i.test(request.url) && !(Date.now() - heard[name] < AWAKE) && !await Promise.race([opening.then(() => true, () => true), new Promise(done => setTimeout(done, 0))])) object(name).soon().catch(() => {});
        const { size, type, once, ...source } = await opening;
        // Cloudflare promises no cache of a data center there, so maybe nobody would see a second file.
        const lasts = !once && (ready() || !new URL(request.url).hostname.endsWith(".workers.dev"));
        const [takesLong, stream] = await long({ body: source.body, size, type }), count = takesLong ? ANIMATIONS : USUAL, called = number => `${place(request)} ${takesLong ? "animations " : ""}${number}`;
        const next = from => { for (let i = from; i < from + count; i++) if (!(Date.now() - failed[called(i % count)] < BROKEN)) return i % count; return from % count; };
        const usual = next(spread(key)), two = !(size > SURE_BYTES) && !(Date.now() - heard[called(usual)] < AWAKE);
        let chosen;
        async function ask(number, body) {
            const where = called(number), started = () => (chosen ??= where) === where;
            heard[where] = undefined;
            const made = await object(where).convert(key, body, options, formats, size, lasts && quiet(where), ...two ? [started, Date.now()] : []).catch(error => { if (two && chosen !== where) failed[where] = Date.now(); throw error; });
            heard[where] = Date.now();
            // It came too late, and has done nothing. A short answer can be here before the call that says that the object runs.
            if (!made || two && !started()) throw unwanted;
            const { better, ...file } = result(made);
            // An object can have ended meanwhile.
            return { ...file, ...better && { async better() { try { return result(await better().catch(() => undefined)); } finally { better[Symbol.dispose]?.(); } } } };
        }
        const one = ask(usual, stream);
        if (!two) return await one;
        let timer;
        const begun = one.catch(error => { if (chosen !== undefined) throw error; }), soon = await Promise.race([begun, new Promise(done => { timer = setTimeout(done, LATE); })]);
        clearTimeout(timer);
        if (soon || chosen !== undefined) return soon ?? await one;
        const other = (async () => {
            const { body } = await open();
            if (chosen === undefined) return await ask(next(usual + 1), body);
            body.cancel?.().catch(() => {});
            throw unwanted;
        })();
        try { return await Promise.any([one, other]); } catch ({ errors }) { throw errors.find(error => error !== unwanted) ?? unwanted; }
    }
    const convert = twice({
        first,
        async alone({ key, options, formats, request, open }) { const { body, size } = await open(); return result(await object(quiet(`${place(request)} ${spread(key) % USUAL}`)).alone(body, options, formats, size)); },
    });
    /** A Worker needs about 3 ms for each megabyte that it looks at. An object has the time for that. If it doesn't answer, the Worker does it all the same. */
    async function strip({ open, request }) {
        const { body, size } = await open();
        if (size && size <= SMALL) { const data = await clean(body); return data ? { data } : null; }
        let timer;
        const late = {}, asked = object(`${place(request)} ${Math.floor(Math.random() * USUAL)}`).fetch("https://kotsubu/", { method: "POST", body }).catch(() => late), one = await Promise.race([asked, new Promise(done => { timer = setTimeout(done, 2 * LATE, late); })]);
        clearTimeout(timer);
        if (one !== late) return one.ok ? { data: one.body } : null;
        asked.then(answer => answer.body?.cancel()).catch(() => {});
    }
    /** For somebody who isn't a visitor: all that the function with this name gives */
    async function work({ task, options, formats, open }) {
        const { body, size } = await open();
        return result(await object(`${place()} ${Math.floor(Math.random() * USUAL)}`).work(task, body, options, formats, size));
    }
    return async job => job.task === "clean" ? await strip(job) : job.task === "convert" && job.request ? await convert(job) : await work(job);
}

/** Files in the storage of an object of this data center */
const files = all => ({
    at: request => all().getByName(`${request.cf?.colo} files`),
    async get(key, request) { const one = await this.at(request).read(key); return one ? new Response(one.data, { headers: one.headers }) : undefined; },
    async set(key, response, request) { await this.at(request).write(key, new Uint8Array(await response.arrayBuffer()), Object.fromEntries(response.headers), LIMITS); },
    async delete(key, request) { await this.at(request).erase(key); },
});
/** What comes first from any of them, or nothing if none of them has it */
const either = all => new Promise(done => { let left = all.length; for (const one of all) one.then(found => found && done(found)).catch(() => {}).finally(() => --left || done()); });

export function cloudflare(options = {}) {
    check(options, ["keep"]);
    return withObjects(() => exports.Images, options);
}
/** The same with another class. The tests have some that fail in all kinds of ways. */
export function withObjects(all, { keep = false } = {}) {
    const run = objects(all), disk = files(all);
    if (typeof keep !== "boolean") throw new KotsubuError("INVALID_OPTIONS", "On Cloudflare, the option keep is true or false.");
    /** Data centers nearby can have a file, too. Then this one also keeps it, unless it has it already, because each write costs two rows. */
    async function near(key, request, own) {
        const file = await nearby(key);
        if (file && own && !file.headers.has(AGAIN)) { const copy = file.clone(); waitUntil(own.then(found => found ? copy.body.cancel() : disk.set(key, copy, request)).catch(() => {})); }
        return file;
    }
    const both = {
        get(key, request) { const own = keep ? disk.get(key, request) : undefined; return either([...own ? [own] : [], ...ready() ? [near(key, request, own)] : []]); },
        // The disk only gets the last file, because each one costs two rows.
        async set(key, response, request) { const other = keep && !response.headers.has(AGAIN) && response.clone(); await Promise.allSettled([other && disk.set(key, other, request), ready() && share(key, response, request)]); },
        async delete(key, request) { if (keep) await disk.delete(key, request); },
    };
    return {
        async run(job) {
            if (usable(all())) return await run(job);
            // That is for everybody who only changes a line and expects that it works.
            if (!said) console.warn("[kotsubu] This Worker converts pictures itself. On the free plan of Cloudflare, it has 10 ms of CPU time, and most pictures need more. Then visitors get an error instead. Export the class Images from the main module, and name it in \"migrations\": https://github.com/cp-20/kotsubu/blob/main/docs/cloudflare.md");
            said = true;
            return await quickly(job);
        },
        cache: { get: key => caches.default.match(key), set: (key, response) => caches.default.put(key, response), delete: key => caches.default.delete(key) },
        // Not even there if it has nothing, so that nobody waits for it
        get keep() { return usable(all()) && (keep || ready()) ? both : undefined; },
        later: waitUntil,
        site: request => env.ASSETS ? env.ASSETS.fetch(request) : fetch(request),
    };
}
