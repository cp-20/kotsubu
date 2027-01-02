// An answer with a picture for a request. This knows what caches need, but not where it runs: that is what a provider says, see provider.d.mts.
import { accepted } from "../engine/accept.mjs";
import { clean } from "../engine/clean.mjs";
import { changed, grace, life, shared } from "./lifetime.mjs";
import { shows, usual } from "./patience.mjs";
import { version } from "../engine/version.mjs";
import { KotsubuError, MAX_INPUT_BYTES, MOST_COMING_BYTES } from "../errors.mjs";
import { AGAIN, FAILED, MADE, SOURCE, inner } from "./notes.mjs";

// These will never work, so nobody has to try them again. Everything else may work a minute later.
const lasting = new Set(["LIMIT_EXCEEDED", "DECODE_FAILED", "UNSUPPORTED_FORMAT", "UNSUPPORTED_CONVERSION", "INVALID_INPUT", "NOT_SMALLER"]);
// Somebody else made these files, and an SVG file can have scripts, which would run with the rights of this website.
const harmless = { "Content-Security-Policy": "default-src 'none'; style-src 'unsafe-inline'; img-src data:; sandbox" };
/** So many seconds later, somebody may look again for a smaller file if there was no time for it. */
const BRIEF = 600;
/** Most files that are kept come within so many ms. After that, this also begins to make the picture, and whoever is first has won. */
const SOON = 40;
/** So many seconds, somebody has an old file, while somebody else looks if there is a newer one. */
const MINUTE = 60;
const text = new TextEncoder(), seconds = () => Math.floor(Date.now() / 1000), same = tag => tag?.replace(/^W\//, "");
/** The original isn't there, or nobody may have it. Whoever does a job passes this on. */
const REFUSED = new Error("There is no original.");
const end = file => { file?.body?.cancel().catch(() => {}); };
const sizeOf = headers => headers.has("Content-Encoding") ? 0 : Number(headers.get("Content-Length")) || 0;
/** A JPEG file becomes a picture while it comes, so nobody ever has all of it. */
const most = headers => /^image\/(?!jpe?g)/i.test(headers.get("Content-Type") ?? "") ? MAX_INPUT_BYTES : MOST_COMING_BYTES;

/** A short name for these bytes */
export const digest = async data => Array.from(new Uint8Array(await crypto.subtle.digest("SHA-256", data)).subarray(0, 12), n => n.toString(16).padStart(2, "0")).join("");
/** An original that is on its way. `take()` gives it, and once more to whoever asks again, because nobody can read a stream twice. */
function coming(open) {
    const first = open();
    let unread = true;
    return {
        first,
        take() { const now = unread ? first : open(); unread = false; return now; },
        /** Nobody needs it any more. */
        drop() { if (unread) first.then(end, () => {}); unread = false; },
    };
}

/** What goes on for a picture right now. A Worker can end in the middle of that, and never says so, so nothing counts for longer than a minute. */
function going() {
    const all = new Map();
    return {
        get(name) { const one = all.get(name); if (one && Date.now() - one.since < 1000 * MINUTE) return one.what; all.delete(name); },
        begin(name, what = true) { all.delete(name); all.set(name, { since: Date.now(), what }); for (const [old, { since }] of all) { if (all.size <= 100 && Date.now() - since < 1000 * MINUTE) break; all.delete(old); } },
        end(name) { all.delete(name); },
    };
}

/** What somebody asks for, as the next one of these numbers, so that strangers can't ask for thousands of sizes */
const next = (value, list) => { const all = [...list].sort((a, b) => a - b); return value > 0 ? all.find(n => n >= value) ?? all.at(-1) : undefined; };

/** The options of a picture for this request. `asked` says which headers they come from. */
function chosen(request, { widths, width, height, dpr, ...options }) {
    const vary = [], asked = name => { vary.push(name); return request.headers.get(name); }, query = new URL(request.url).searchParams;
    if (widths) {
        const usual = width ?? Math.max(...widths);
        width = next(Number(query.get("w")), widths) ?? usual;
        // The shape stays the same for each width.
        if (options.fit === "cover" && height) height = Math.max(1, Math.round(height * width / usual));
    }
    if (dpr === "auto") dpr = next(Number(query.get("dpr") ?? asked("Sec-CH-DPR")), [1, 2, 3]) ?? 1;
    const settings = { ...options, ...width !== undefined && { width }, ...height !== undefined && { height }, ...dpr !== undefined && dpr !== 1 && { dpr } };
    if (!settings.format) {
        // All browsers together only have three kinds of answers.
        const shown = accepted(asked("Accept"));
        settings.accept = ["avif", "webp", "jpeg", "png"].filter(format => shown.includes(format));
    }
    return { settings, vary };
}

/**
 * `formats` is the name of what can be read and written, see formats.mjs. The function that this gives takes, next to the options of a picture:
 * - `open()`: the original as a Response. `address` is where it is, if it has one: then it can say that nothing has changed.
 * - `key`: what names it. Without one, nobody else gets the result.
 * - `cacheControl`: in place of what the original says.
 * - `smaller`: the original is what visitors had until now. So a result with more bytes is none, and who would wait too long gets the original. All others have asked for
 *   this picture, and wait for it.
 */
export function answering(provider, { formats = "", onError }) {
    const { cache, later } = provider, renewing = going(), rough = going();

    return async function (request, { open: ask, address, key, cacheControl, smaller, ...options }) {
        const { settings, vary } = chosen(request, options), head = request.method === "HEAD";
        // All of it, so that nobody can find another picture with the same name. Only very long ones get a hash, because addresses have a limit.
        const whole = encodeURIComponent(JSON.stringify([key, settings, formats])), name = whole.length < 8000 ? whole : await digest(text.encode(whole));
        const place = new URL(`/.kotsubu/${name}`, request.url).href, stored = new URL(`/.kotsubu/${version}/${name}`, request.url).href, noted = place + "/again";
        const { keep } = provider, put = async (at, response) => cache.set(at, response, request), open = async headers => await ask(headers) ?? new Response(null, { status: 404 });
        /** What goes on when the visitor has the answer. It never fails. Without `later`, the visitor waits for it. */
        const after = async work => { const rest = work.catch(() => {}); if (later) later(rest); else await rest; };

        function answer(response) {
            if (inner.some(name => response.headers.has(name))) { response = new Response(response.body, response); for (const name of inner) response.headers.delete(name); }
            const tag = response.headers.get("ETag"), known = request.headers.get("If-None-Match");
            if (tag && known?.split(",").some(one => one.trim().replace(/^W\//, "") === tag)) { end(response); return new Response(null, { status: 304, headers: response.headers }); }
            return head ? new Response(null, response) : response;
        }
        const refuse = (status, file) => { end(file); return new Response(null, { status, headers: { "Cache-Control": "no-store" } }); };

        /**
         * A new answer. `before` is the problem that the cache has noted. With `late`, nobody waits for it, and the cache has a file with so many bytes, which a smaller
         * one should replace. Nobody needs it any more if `gone()`.
         */
        async function create(before, late, gone = () => false) {
            const source = coming(open), job = { task: "convert", key: name, options: settings, formats, request, hurry: !late, async open() {
                const file = await source.take(), size = sizeOf(file.headers);
                if (!file.ok || !file.body) { end(file); throw REFUSED; }
                if (size > most(file.headers)) { end(file); throw new KotsubuError("LIMIT_EXCEEDED", `The source has more than ${most(file.headers) >> 20} MiB.`); }
                // If nobody keeps the result, nobody has to keep the source for a smaller one.
                return { body: file.body, size, type: file.headers.get("Content-Type") ?? undefined, ...!keeps(file.headers) && { once: true } };
            } };
            let problem = before;
            const keeps = headers => key !== undefined && shared(cacheControl ?? headers.get("Cache-Control") ?? "");
            /** Somewhere else, a job can fail for reasons that are gone right after that. So it gets a second chance. */
            async function make() {
                for (let left = late ? 1 : 2; left; left--) try {
                    const made = await provider.run(job), length = smaller && sizeOf((await source.first).headers);
                    if (made && length && made.data.length >= length) throw new KotsubuError("NOT_SMALLER", "The picture is as small as it gets.");
                    return made;
                } catch (error) {
                    if (error === REFUSED) return;
                    problem = error?.code ?? "CODEC_ERROR";
                    if (problem === "INVALID_OPTIONS") throw error;
                    if (lasting.has(problem)) left = 1;
                    if (left === 1 && !late && !gone() && problem !== "NOT_SMALLER") onError(error, request);
                }
            }
            // The work begins while the original is still on its way, because something may have to start there, too.
            const work = before ? Promise.resolve() : make();
            work.catch(() => {});
            const file = await source.first;
            if (!file.ok || !file.body) return refuse(file.ok ? 404 : file.status, file);
            const from = file.headers, lifetime = cacheControl ?? from.get("Cache-Control") ?? "public, max-age=86400", type = from.get("Content-Type");
            const headers = { "Cache-Control": lifetime, "X-Content-Type-Options": "nosniff", ...vary.length && { Vary: vary.join(", ") }, ...vary.includes("Sec-CH-DPR") && { "Accept-CH": "Sec-CH-DPR" } };
            // Nobody would see a second file that no cache takes.
            const stays = keeps(from);
            // Somebody who has to say who they are, or gets a cookie, may see something else than others.
            const personal = from.has("Set-Cookie") || /\*|cookie|authorization/i.test(from.get("Vary") ?? "") || request.headers.has("Authorization") && !/public|s-maxage|must-revalidate/.test(cacheControl ?? from.get("Cache-Control") ?? "");

            /** Only files that go somewhere else say where they are from. In the cache, each visitor would pay for taking that out again. */
            const answerWith = async ({ data, contentType, tag }, { unfinished, goes } = {}) => new Response(data, { headers: { ...headers, "Content-Type": contentType, ETag: `"${tag ?? await digest(data)}"`, ...unfinished && { [AGAIN]: `${Date.now() + 1000 * BRIEF} ${data.length}` }, ...goes && { [MADE]: seconds(), [SOURCE]: JSON.stringify({ etag: from.get("ETag"), modified: from.get("Last-Modified"), size: from.get("Content-Length"), lifetime }) } } });
            /** For those who come later. Nothing smaller follows, at least not soon. */
            const keepIt = async (made, unfinished) => { await Promise.allSettled([put(place, await answerWith(made, { unfinished })), keep && !personal && keep.set(stored, await answerWith(made, { unfinished, goes: true }), request)]); };
            /** All who come later get the smaller file. Until it's there, they get the first one from here, or from whoever has made it. So the cache only gets one. */
            async function better(first, answered) {
                if (rough.get(place)) return;
                rough.begin(place, { data: first.data, headers: [...answered.headers] });
                try {
                    // null: there is none. Nothing: there was no time to look for it.
                    const second = await provider.run({ ...job, hurry: false }).catch(() => undefined);
                    await keepIt(second?.data.length < first.data.length ? second : first, second === undefined);
                } finally { rough.end(place); source.drop(); }
            }
            if (late) {
                const made = stays ? await work : undefined;
                source.drop();
                if (made?.data.length < late) await keepIt(made);
                else if (made !== undefined) await put(noted, new Response(null, { headers: { "Cache-Control": lifetime } }));
                return;
            }
            // A problem that can be gone in a minute is no reason for more than that.
            const during = problem => ({ "Cache-Control": lasting.has(problem) ? lifetime : `public, max-age=${MINUTE}`, [FAILED]: problem }), note = async problem => put(place, new Response(null, { headers: during(problem) }));
            /** Without the place where a photo was taken, as in a converted file. Where that isn't possible, nobody gets the file. */
            async function asIs(file, problem) {
                let unread = file, rest = null;
                const open = async () => { const now = unread ?? await source.take(); unread = undefined; if (!now.ok || !now.body) { end(now); throw REFUSED; } return { body: now.body, size: sizeOf(now.headers), type }; };
                if (!head) {
                    // null: it can't do that either. Nothing: it doesn't do such work.
                    const cleaned = await provider.run({ ...job, task: "clean", options: {}, hurry: true, open }).catch(() => undefined);
                    rest = cleaned === undefined ? await open().then(({ body }) => clean(body), () => undefined) : cleaned?.data;
                }
                end(unread);
                return rest === undefined ? refuse(415) : new Response(rest, { headers: { ...headers, ...harmless, "Content-Type": type, ...during(problem) } });
            }

            // Another shape or one frame of an animation is another picture, so nobody gets the original for these. Without a cache, each visitor would get it again.
            if (smaller && later && stays && !before && settings.fit !== "cover" && settings.frame === undefined && shows(type, settings, accepted)) {
                let timer;
                const late = {}, limit = usual(sizeOf(from)), first = await Promise.race([work, new Promise(done => { timer = setTimeout(done, limit, late); })]);
                clearTimeout(timer);
                if (first === late) {
                    // The source can take long, too. Whoever is first has won.
                    const other = source.take().catch(() => {}), now = await Promise.race([work.then(made => ({ made })), other]);
                    if (now?.ok && now.body && now.headers.get("Content-Type") === type) {
                        // If this one never ends, the note does after a minute, and somebody tries it again.
                        const slow = note("TOO_SLOW").catch(() => {});
                        later((async () => {
                            const made = await work.catch(error => { onError(error, request); });
                            await slow;
                            if (!made) return await note(problem);
                            const response = await answerWith(made);
                            await put(place, response.clone());
                            await (made.rough ? better(made, response) : keepIt(made));
                        })().catch(() => {}));
                        return answer(await asIs(now, "TOO_SLOW"));
                    }
                    other.then(end);
                }
            }
            const made = await work;
            if (gone()) { source.drop(); return; }
            if (made) {
                const response = await answerWith(made);
                if (stays) await after(made.rough && later ? better(made, response) : keepIt(made));
                else source.drop();
                return answer(response);
            }
            // The picture as it is, which is better than none
            const original = await source.take();
            if (stays && !before && problem) await note(problem);
            if (!original.ok || !/^image\//.test(original.headers.get("Content-Type") ?? "")) return refuse(original.ok ? 415 : original.status, original);
            return answer(await asIs(original, problem));
        }

        /** A smaller file for those who come later. The note keeps others from doing the same, and from trying it all the time if it fails. */
        async function renew(size) {
            if (renewing.get(place)) return;
            renewing.begin(place);
            try {
                if (await cache.get(noted, request)) return;
                await put(noted, new Response(null, { headers: { "Cache-Control": `public, max-age=${BRIEF}` } }));
                await create(undefined, size);
            } finally { renewing.end(place); }
        }

        /** A file that was kept. If its time is over, somebody has to ask the source if it's still the same, but usually no visitor waits for that. */
        async function old(kept) {
            const was = JSON.parse(kept.headers.get(SOURCE)), says = was.lifetime, made = Number(kept.headers.get(MADE)), age = Math.max(0, seconds() - made), left = life(says) - age, data = await kept.arrayBuffer();
            const headers = new Headers(kept.headers), as = says => { headers.set("Cache-Control", says); return new Response(data, { headers }); };
            for (const name of [MADE, SOURCE]) headers.delete(name);
            if (left > 0) { const rest = changed(says, n => Math.max(0, n - age)); await after(put(place, as(rest))); return answer(as(rest)); }
            const brief = () => as(changed(says, n => Math.min(n, MINUTE)));
            /** What the source says now. A number is the status of a picture that is gone, or that nobody may see any more. */
            async function state() {
                try {
                    const file = await open({ ...was.etag && { "If-None-Match": was.etag }, ...was.modified && { "If-Modified-Since": was.modified } }), now = name => file.headers.get(name);
                    end(file);
                    if (file.status === 304) return "same";
                    if ([401, 403, 404, 410].includes(file.status)) return file.status;
                    if (!file.ok) return "unknown";
                    return shared(cacheControl ?? now("Cache-Control") ?? "") && (was.etag ? same(was.etag) === same(now("ETag")) : was.modified && was.modified === now("Last-Modified") && was.size === now("Content-Length")) ? "same" : "changed";
                } catch { return "unknown"; }
            }
            const stamped = () => { const one = new Headers(kept.headers); one.set(MADE, seconds()); return new Response(data, { headers: one }); };
            // Each write can cost something, so this only happens once a day. Until then, its time is over there, which only means another question.
            const again = async () => { await Promise.allSettled([put(place, as(says)), age > 86400 && keep.set(stored, stamped(), request)]); };
            const drop = async () => { await Promise.allSettled([cache.delete(place, request), keep.delete(stored, request)]); };
            async function anew() {
                const response = await create();
                if (!response.ok || response.headers.has(FAILED) || !shared(response.headers.get("Cache-Control") ?? "")) await drop();
                return response;
            }
            if (-left <= grace(says) && later) {
                later((async () => {
                    if (renewing.get(place)) return;
                    renewing.begin(place);
                    let changed;
                    try {
                        // Most sources say at once that they are the same. Each file that goes into the cache takes time, so there is only one then.
                        let slow;
                        const asked = state(), now = await Promise.race([asked, new Promise(done => { slow = setTimeout(done, 1000); })]);
                        clearTimeout(slow);
                        if (now === "same") return await again();
                        // Everybody else gets this one meanwhile, and nobody asks the source again.
                        if (!(now > 0)) await put(place, brief());
                        const then = now ?? await asked;
                        if (then === "same") await again(); else if (then > 0) await drop(); else changed = then === "changed";
                    } finally { renewing.end(place); }
                    if (changed) end(await anew());
                })().catch(() => {}));
                return answer(brief());
            }
            const now = await state();
            if (now === "changed") return await anew();
            if (now > 0) { await after(drop()); return refuse(now); }
            await after(now === "same" ? again() : put(place, brief()));
            return answer(now === "same" ? as(says) : brief());
        }

        if (key === undefined) return await create();
        const found = await cache.get(place, request), before = found?.headers.get(FAILED);
        if (before) return await create(before);
        if (found) {
            const [since, size] = found.headers.get(AGAIN)?.split(" ").map(Number) ?? [];
            if (since < Date.now() && later) later(renew(size).catch(() => {}));
            return answer(found);
        }
        const now = rough.get(place);
        if (now) return answer(new Response(now.data, { headers: now.headers }));
        if (!keep) return await create();
        let gone = false, early, timer;
        const begun = new Promise(done => { timer = setTimeout(() => { early = create(undefined, undefined, () => gone); early.then(() => done(), () => done()); }, SOON); });
        const kept = await Promise.race([(async () => keep.get(stored, request))().catch(() => {}), begun]);
        clearTimeout(timer);
        if (!kept?.headers.has(SOURCE)) return await (early ?? create());
        gone = true;
        early?.catch(() => {});
        return await old(kept);
    };
}
