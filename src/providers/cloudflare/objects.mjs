// The Durable Objects for pictures, as `heavy` and `cache` of serve()
import { exports, waitUntil } from "cloudflare:workers";
import { MOST_COMING_BYTES, SURE_BYTES } from "../../errors.mjs";
import { convert, KotsubuError } from "../../worker.mjs";
import { clean } from "../../engine/clean.mjs";
import { inLine } from "../../serve/line.mjs";
import { long } from "../../engine/long.mjs";
import all from "../../parts/all.mjs";
import { near } from "./near.mjs";
import { nobodyChose } from "../../engine/options.mjs";
import { opening, stepsOf } from "../../engine/steps.mjs";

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
/**
 * Large sources begin to become pictures while they come, but not GIF files: these take seconds of CPU time. With 20 of them at once, pieces of the others
 * waited so long for the thread that Cloudflare ended the object ("Requests queued for too long") for one in seven. It was also one in 120 if only the first one began early, and one in eight with 16 objects only for them.
 */
export const comes = opening(stepsOf(all.filter(part => part.reads !== "gif")));
/** Who has the turn for a file that needs most of the memory of this thread, for all of its objects */
export const large = {};
const here = inLine(convert, { opens: comes, large });
/** An object that has run before answers at once, and most others start within half a second. After so many ms, another one gets the same work. */
export const LATE = 700;
/** Originals with so many bytes take less than 1 ms of the Worker. */
const SMALL = 256 << 10;
/** An object that has answered in the last so many ms still runs, so nobody has to watch its start. */
const AWAKE = 30_000;
/** Right after an upload, Cloudflare can't start some objects at all. If somebody asks the same one again, it fails again. So others get the work for so many ms. */
const BROKEN = 10_000;

/** What one object may keep, and how many rows it may write in a day. Most files have less than 100 KB, and each needs two rows. */
const USUAL = { bytes: 256 << 20, rows: 2000 };
/** `store` for serve(): files that stay in an object of this data center */
function files(all, more) {
    const limits = { ...USUAL, ...more === true ? {} : more }, at = request => all().getByName(`${request.cf?.colo} files`);
    for (const name of ["bytes", "rows"]) if (!(limits[name] > 0)) throw new KotsubuError("INVALID_OPTIONS", `${name} of the option store must be a number above 0.`);
    return {
        async match(key, request) { const one = usable(all()) && await at(request).read(key); return one ? new Response(one.data, { headers: one.headers }) : undefined; },
        async put(key, response, request) { if (usable(all())) await at(request).write(key, new Uint8Array(await response.arrayBuffer()), Object.fromEntries(response.headers), limits); },
        async delete(key, request) { if (usable(all())) await at(request).erase(key); },
    };
}

/**
 * `heavy` and `cache` for serve(). An object works on one picture at a time, so there are several for each data center. The same picture
 * always goes to the same one. Some objects need many seconds to start. Then the next one
 * gets the picture, too, and whoever starts first makes it, except for files above 8 MiB, which would come twice.
 * Large animations have objects of their own, so that no photo waits for them. They need seconds, so there are more of these. Whoever chooses the number of objects gets just that.
 */
export function cloudflare({ objects, each, animations = each ? 0 : 16, store } = {}) {
    each ??= 4;
    const heard = {}, failed = {};
    // This Worker stays in one data center.
    let colo;
    const platform = {
        async heavy({ key, body, size, type, options, request, improve, again, late }) {
            const all = objects ?? exports.Images;
            if (!usable(all)) throw new KotsubuError("INVALID_OPTIONS", 'Export the class Images from the main module of the Worker, and name it in "migrations" of its configuration.');
            // An object stays where somebody has asked for it first. Without a request, nobody knows where that is, so each isolate has its own ones.
            const place = request ? colo = request.cf?.colo : isolate ??= crypto.randomUUID();
            // Cloudflare promises no cache of a data center there, so maybe nobody would see a second file.
            const lasts = improve && (near.ready() || !new URL(request.url).hostname.endsWith(".workers.dev"));
            const [takesLong, source] = animations > 0 ? await long({ body, size, type }) : [false, body], count = takesLong ? animations : each, called = number => `${place} ${takesLong ? "animations " : ""}${number}`;
            const next = from => { for (let i = from; i < from + count; i++) if (!(Date.now() - failed[called(i % count)] < BROKEN)) return i % count; return from % count; };
            const usual = next(spread(key)), two = again && !(size > SURE_BYTES) && count > 1 && !(Date.now() - heard[called(usual)] < AWAKE);
            if (late) {
                const made = await all.getByName(called(usual)).renew(source, options, size);
                if (made?.code) throw new KotsubuError(made.code, made.message);
                return made;
            }
            let chosen;
            async function ask(number, body) {
                const name = called(number), object = all.getByName(name), started = () => (chosen ??= name) === name;
                heard[name] = undefined;
                const result = await object.convert(key, body, options, size, lasts, ...two ? [started, Date.now()] : []).catch(error => { if (two && chosen !== name) failed[name] = Date.now(); throw error; });
                heard[name] = Date.now();
                // It came too late, and has done nothing. A short answer can be here before the call that says that the object runs.
                if (!result || two && !started()) throw unwanted;
                const { code, message, improve: more, ...made } = result;
                if (code) throw new KotsubuError(code, message);
                if (!more) return made;
                // Also if the object has ended meanwhile
                return { ...made, improve: async () => { const better = await object.improve(key).catch(() => null); return better === null ? { ...made, unfinished: true } : better; } };
            }
            const first = ask(usual, source);
            if (!two) return await first;
            let timer;
            const begun = first.catch(error => { if (chosen !== undefined) throw error; });
            const soon = await Promise.race([begun, new Promise(done => { timer = setTimeout(done, LATE); })]);
            clearTimeout(timer);
            if (soon || chosen !== undefined) return soon ?? await first;
            const second = (async () => {
                const body = await again();
                if (body && chosen === undefined) return await ask(next(usual + 1), body);
                body?.cancel?.().catch(() => {});
                throw unwanted;
            })();
            try { return await Promise.any([first, second]); } catch ({ errors }) { throw errors.find(error => error !== unwanted) ?? unwanted; }
        },
        // A Worker needs about 3 ms for each megabyte that it looks at. An object has the time for that. If it doesn't answer, the Worker does it all the same.
        async strip({ body, size, request, again }) {
            const all = objects ?? exports.Images;
            if (!usable(all) || size && size <= SMALL) return await clean(body);
            let timer;
            const late = {}, stripped = all.getByName(`${request.cf?.colo} ${Math.floor(Math.random() * each)}`).fetch("https://kotsubu/", { method: "POST", body }).catch(() => late);
            const first = await Promise.race([stripped, new Promise(done => { timer = setTimeout(done, 2 * LATE, late); })]);
            clearTimeout(timer);
            if (first !== late) return first.ok ? first.body : undefined;
            stripped.then(answer => answer.body?.cancel()).catch(() => {});
            const same = await again();
            return same && await clean(same);
        },
        cache: near(() => colo),
        ...store && { store: files(() => objects ?? exports.Images, store) },
        after: waitUntil,
    };
    platform.heavy.most = MOST_COMING_BYTES;
    // An object needs a while to start, and the source a while to come. So both happen at the same time. One that has just answered still runs.
    // Nobody knows yet if it's a large animation, which then gets another object.
    platform.heavy.soon = ({ key, request }) => {
        const all = objects ?? exports.Images, name = `${request.cf?.colo} ${spread(key) % each}`;
        if (usable(all) && !(Date.now() - heard[name] < AWAKE)) all.getByName(name).soon().catch(() => {});
    };
    return platform;
}

/** The same, but without an object, this Worker converts pictures itself. That is for everybody who only changes a line and expects that it works. */
export function anywhere(options = {}) {
    const all = cloudflare(options), platform = {
        ...all,
        heavy(job) {
            if (usable(options.objects ?? exports.Images)) return all.heavy(job);
            if (!said) console.warn("[kotsubu] This Worker converts pictures itself. On the free plan of Cloudflare, it has 10 ms of CPU time, and most pictures need more. Then visitors get an error instead. With a Durable Object, this limit doesn't count: https://github.com/cp-20/kotsubu/blob/main/docs/serve.md#cloudflare-workers");
            said = true;
            // That is for an object, and there is none.
            return here(job.body, nobodyChose(job.options) ? { ...job.options, effort: undefined, _: undefined } : job.options, job.size);
        },
    };
    platform.heavy.most = MOST_COMING_BYTES;
    return platform;
}
