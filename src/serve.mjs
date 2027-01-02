// A server for pictures, as a function from a Request to a Response. Nothing here belongs to one platform.
import { accepted } from "./engine/accept.mjs";
import { clean } from "./engine/clean.mjs";
import { readInput } from "./engine/input.mjs";
import { LIGHT_BYTES, light } from "./engine/light.mjs";
import { shows, usual } from "./engine/patience.mjs";
import { KotsubuError, MAX_INPUT_BYTES, SURE_BYTES } from "./errors.mjs";

const invalid = message => { throw new KotsubuError("INVALID_OPTIONS", message); };
// These will never work, so nobody has to try them again. Everything else may work a minute later.
const lasting = new Set(["LIMIT_EXCEEDED", "DECODE_FAILED", "UNSUPPORTED_FORMAT", "UNSUPPORTED_CONVERSION", "INVALID_INPUT"]), failed = "X-Kotsubu-Error";
// Somebody else made these files, and an SVG file can have scripts, which would run with the rights of this website.
const harmless = { "Content-Security-Policy": "default-src 'none'; style-src 'unsafe-inline'; img-src data:; sandbox" };
const text = new TextEncoder();
// There was no time or no room to look for a smaller file than this one. From this time on, in milliseconds, somebody may try it again. Behind it are the bytes that it has.
const retry = "X-Kotsubu-Again", BRIEF = 600;

/** A short name for these bytes */
export const digest = async data => Array.from(new Uint8Array(await crypto.subtle.digest("SHA-256", data)).subarray(0, 12), n => n.toString(16).padStart(2, "0")).join("");

/** The newest results, for one process. Any object with match() and put() can take its place, such as a Cache of the browser's API. */
export function memory(most = 64 << 20) {
    const all = new Map();
    let used = 0;
    const drop = key => { used -= all.get(key)?.data.length ?? 0; all.delete(key); };
    return {
        match(key) {
            const found = all.get(key);
            if (!found) return;
            all.delete(key);
            if (found.until < Date.now()) { used -= found.data.length; return; }
            all.set(key, found);
            return new Response(found.data, { headers: found.headers });
        },
        async put(key, response) {
            const says = response.headers.get("Cache-Control") ?? "", seconds = Number(/(?:s-maxage|max-age)\s*=\s*(\d+)/.exec(says)?.[1] ?? 0);
            const data = new Uint8Array(await response.arrayBuffer());
            if (/no-store|no-cache|private/.test(says) || !seconds || data.length > most) return;
            drop(key);
            all.set(key, { data, headers: [...response.headers], until: Date.now() + 1000 * seconds });
            used += data.length;
            for (const old of all.keys()) { if (used <= most) break; drop(old); }
        },
    };
}

/** All bytes of a stream, or nothing if there are more than that */
async function upTo(most, body) {
    try {
        const bytes = await readInput(body, { most });
        // Without the room behind them, which would go along to another thread or computer.
        return bytes.length < bytes.buffer.byteLength ? bytes.slice() : bytes;
    } catch (error) { if (error?.code !== "LIMIT_EXCEEDED") throw error; }
}

/** What somebody asks for, as the next one of these numbers, so that strangers can't ask for thousands of sizes */
const next = (value, list) => { const all = [...list].sort((a, b) => a - b); return value > 0 ? all.find(n => n >= value) ?? all.at(-1) : undefined; };

/**
 * `convert` makes light pictures right here, and `heavy` all others somewhere else. One of them is enough. `cache` keeps the results. `after` gets what goes
 * on when the visitor has the answer, where a platform has to know that. Larger sources than `maxBytes` stay as they are. With `strip: false`, they keep the camera's data.
 * A JPEG file can have as many bytes as `heavy.most` says. All others can have 32 MiB.
 * `onError` gets what went wrong when a visitor gets the picture as it is, which nobody would notice otherwise.
 */
export function serve({ convert, heavy, strip = true, cache, after, maxBytes, onError = (error, request) => console.error(`${request.url} stays as it is:`, error) } = {}) {
    if (!convert && !heavy) invalid("serve() needs convert, heavy, or both.");
    // Without `heavy`, many files can be in memory at once, and nobody knows the others.
    const sure = file => !heavy ? SURE_BYTES : /^image\/(?!jpe?g)/i.test(file.headers.get("Content-Type") ?? "") ? MAX_INPUT_BYTES : heavy.most ?? MAX_INPUT_BYTES;
    if (maxBytes !== undefined && !(maxBytes > 0)) invalid("maxBytes must be a number above 0.");
    if (typeof strip !== "boolean" && typeof strip !== "function") invalid("strip must be true or false.");
    const stripped = typeof strip === "function" ? strip : ({ body }) => strip ? clean(body) : body;
    if (cache && !(cache.match && cache.put)) invalid("The cache needs match() and put().");

    // With `await` for each one: before the compatibility date 2026-03-03, a Worker reports each failed promise that nobody waits for yet, even if somebody does right after that.
    async function make(file, options, key, request, improve, open, late) {
        if (!heavy) return await convert(file.body, options);
        const big = { cpuMs: Infinity, ...options };
        let body = file.body;
        if (convert && file.size && file.size <= LIGHT_BYTES) {
            body = new Uint8Array(await file.arrayBuffer());
            if (light(body, options)) return await convert(body, options);
        }
        const again = async () => {
            if (body.length) return body;
            const file = await open();
            if (file.ok && file.body) return file.body;
            file.body?.cancel().catch(() => {});
        };
        return await heavy({ key, body, size: file.size, options: big, request, improve, again, ...late && { late: true } });
    }
    const renewing = new Set();

    /**
     * The answer for a picture. `source` is an address, or a function that gives a Response. All other options are those of convert().
     * After `patience` milliseconds, a visitor gets the picture as it is, and the smaller one goes to the cache when it's ready. */
    return async function (request, { source, key, cacheControl, widths, width, height, dpr, patience, ...options } = {}) {
        if (request.method !== "GET" && request.method !== "HEAD") return new Response(null, { status: 405, headers: { Allow: "GET, HEAD" } });
        const own = typeof source === "function";
        if (!own && typeof source !== "string" && !(source instanceof URL)) invalid("The option source must be an address, or a function that gives a Response.");
        const vary = [], asked = name => { vary.push(name); return request.headers.get(name); }, query = new URL(request.url).searchParams;
        if (widths) {
            const usual = width ?? Math.max(...widths);
            width = next(Number(query.get("w")), widths) ?? usual;
            // The shape stays the same for each width.
            if (options.fit === "cover" && height) height = Math.max(1, Math.round(height * width / usual));
        }
        if (dpr === "auto") dpr = next(Number(query.get("dpr") ?? asked("Sec-CH-DPR")), [1, 2, 3]) ?? 1;
        const settings = { ...options, ...width !== undefined && { width }, ...height !== undefined && { height }, ...dpr !== undefined && dpr !== 1 && { dpr } };
        if (!settings.format && settings.accept === undefined) {
            // All browsers together only have three kinds of answers.
            const shown = accepted(asked("Accept"));
            settings.accept = ["avif", "webp", "jpeg", "png"].filter(format => shown.includes(format));
        }
        // All of it, so that nobody can find another picture with the same name. Only very long ones get a hash, because addresses have a limit.
        const whole = encodeURIComponent(JSON.stringify([key ?? (own ? request.url : String(source)), settings, String(settings.cpuMs)])), name = whole.length < 8000 ? whole : await digest(text.encode(whole));
        const place = new URL(`/.kotsubu/${name}`, request.url).href, head = request.method === "HEAD";

        function answer(response) {
            if (response.headers.has(retry)) { response = new Response(response.body, response); response.headers.delete(retry); }
            const tag = response.headers.get("ETag"), known = request.headers.get("If-None-Match");
            if (tag && known?.split(",").some(one => one.trim().replace(/^W\//, "") === tag)) { response.body?.cancel(); return new Response(null, { status: 304, headers: response.headers }); }
            return head ? new Response(null, response) : response;
        }
        // Errors of the network are no answers that somebody should keep.
        const open = async () => { const file = await (own ? source() : fetch(source)); return file ?? new Response(null, { status: 404 }); };
        /**
         * A new answer. `before` is the problem that the cache has noted. Nobody needs it any more if `gone`. With `late`, nobody waits for it, and the cache has a
         * file with so many bytes, which a smaller one should replace.
         */
        let gone = false, early;
        const create = async (before, late) => {
            const refuse = (status, file) => { file.body?.cancel().catch(() => {}); return new Response(null, { status, headers: { "Cache-Control": "no-store" } }); };
            const file = await open(), length = Number(file.headers.get("Content-Length")) || 0;
            if (!file.ok || !file.body) return refuse(file.ok ? 404 : file.status, file);
            const lifetime = cacheControl ?? file.headers.get("Cache-Control") ?? "public, max-age=86400", headers = { "Cache-Control": lifetime, "X-Content-Type-Options": "nosniff", ...vary.length && { Vary: vary.join(", ") }, ...vary.includes("Sec-CH-DPR") && { "Accept-CH": "Sec-CH-DPR" } };
            // Nobody would see a second file that no cache takes.
            const stays = !!cache && !/no-store|no-cache|private/.test(headers["Cache-Control"]);
            const wish = maxBytes <= sure(file), most = wish ? maxBytes : sure(file);
            let problem = before ?? "LIMIT_EXCEEDED", original = file, bytes;
            if (patience !== undefined && patience !== "auto" && !(typeof patience === "number" && patience >= 0) && typeof patience !== "function") invalid('patience must be a number of milliseconds, or "auto".');
            // Whoever has set the limit wants this, so it's no news.
            if (!before && length > most && !wish) onError(new KotsubuError(problem, `The source has more than ${most >> 20} MiB.`), request);
            // Somewhere else, a call can fail for reasons that are gone right after that. So it gets a second chance.
            async function convertIt() {
                for (let left = before || length > most ? 0 : heavy && !late ? 2 : 1; left && original.ok && original.body; left--) try {
                    const own = original;
                    let file = { body: own.body, size: length, arrayBuffer: () => own.arrayBuffer() };
                    // Nobody knows how long these are before they end: the header is about the compressed bytes.
                    if (wish && (!length || own.headers.has("Content-Encoding"))) {
                        bytes = await upTo(Math.min(most, MAX_INPUT_BYTES), own.body);
                        if (!bytes) { problem = "LIMIT_EXCEEDED"; original = await open(); return; }
                        file = { body: bytes, size: bytes.length, arrayBuffer: () => bytes.buffer };
                    }
                    return await make(file, settings, name, request, stays, open, late);
                } catch (error) {
                    problem = error?.code ?? "CODEC_ERROR";
                    if (problem === "INVALID_OPTIONS") throw error;
                    if (lasting.has(problem)) left = 1;
                    if (left === 1 && !gone) onError(error, request);
                    // Somebody has read the stream already.
                    original = await open();
                }
            }
            const answerWith = async ({ data, contentType, tag, unfinished }) => new Response(data, { headers: { ...headers, "Content-Type": contentType, ETag: `"${tag ?? await digest(data)}"`, ...unfinished && { [retry]: `${Date.now() + 1000 * BRIEF} ${data.length}` } } });
            /** All who come later get the smaller file. If anything fails, they get this one. */
            async function keep(made, first, last = made.improve || !made.held) {
                await first;
                const better = await made.improve?.().catch(() => {}), best = better ?? made;
                if (better || made.held && made.improve) await cache.put(place, await answerWith(best));
                // Whoever gets it from somewhere else would never hear of a better one. If somebody else waits for that, this isn't the last one.
                if (last) await cache.share?.(place, await answerWith(best));
            }
            if (late) {
                const made = stays ? await convertIt() : undefined;
                original.body?.cancel().catch(() => {});
                if (made?.data.length < late) await keep(made, cache.put(place, await answerWith(made)));
                else if (made) await cache.put(noted, new Response(null, { headers: { "Cache-Control": lifetime } }));
                return;
            }
            // A problem that can be gone in a minute is no reason for more than that.
            const during = problem => ({ "Cache-Control": lasting.has(problem) ? lifetime : "public, max-age=60", [failed]: problem });
            // Without the place where a photo was taken, as in a converted file. Where that isn't possible, nobody gets the file.
            const asIs = async (file, type, problem) => {
                const again = async () => { const file = await open(); return file.ok && file.body || undefined; };
                if (head) file.body?.cancel().catch(() => {});
                const rest = head || !file.body || await stripped({ body: file.body, size: Number(file.headers.get("Content-Length")) || 0, request, again });
                return rest ? new Response(rest === true ? null : rest, { headers: { ...headers, ...harmless, "Content-Type": type, ...during(problem) } }) : new Response(null, { status: 415, headers: { "Cache-Control": "no-store" } });
            };
            const note = async problem => cache.put(place, new Response(null, { headers: during(problem) }));

            // Only who knows that everybody may see the originals can say this. Another shape or one frame of an animation is another picture, so "auto" isn't for these.
            // Without a cache, each visitor would get the original again.
            const plain = settings.fit !== "cover" && settings.frame === undefined, limit = typeof patience === "function" ? patience(length) : patience === "auto" ? plain ? usual(length) : Infinity : patience ?? Infinity, type = file.headers.get("Content-Type");
            const work = convertIt();
            let made;
            if (heavy && stays && !before && length <= most && limit < 2 ** 31 && shows(type, settings, accepted)) {
                let timer;
                const late = {}, soon = new Promise(done => { timer = setTimeout(done, limit, late); });
                made = await Promise.race([work, soon]);
                clearTimeout(timer);
                if (made === late) {
                    // The source can take long, too. Whoever is first has won.
                    const other = (async () => bytes?.length ? new Response(bytes, { headers: file.headers }) : await open())().catch(() => {}), first = await Promise.race([work.then(made => ({ made })), other]);
                    if (first?.ok && first.body && first.headers.get("Content-Type") === type) {
                        const slow = new KotsubuError("TOO_SLOW", `The conversion has taken more than ${Math.round(limit)} ms. It goes on for the next visitors.`);
                        onError(slow, request);
                        // If this one never ends, the note does after a minute, and somebody tries it again.
                        const noted = note(slow.code).catch(() => {}), rest = (async () => {
                            const made = await work.catch(error => { onError(error, request); });
                            await noted;
                            if (made) return await keep({ ...made, held: false }, cache.put(place, await answerWith(made)), made.improve || !made.held);
                            original.body?.cancel().catch(() => {});
                            await note(problem);
                        })().catch(() => {});
                        after?.(rest);
                        return answer(await asIs(first, type, slow.code));
                    }
                    other.then(file => file?.body?.cancel().catch(() => {}));
                    made = await work;
                }
            } else made = await work;
            if (gone) { original.body?.cancel().catch(() => {}); return; }
            if (made) {
                const response = await answerWith(made);
                if (cache) {
                    const first = made.held ? undefined : (async () => cache.put(place, response.clone()))(), all = keep(made, first).catch(() => {});
                    if (after) after(all); else await first;
                }
                return answer(response);
            }
            // The picture as it is, which is better than none
            const kind = original.headers.get("Content-Type") ?? "";
            if (cache && !before) await note(problem);
            if (!original.ok || !/^image\//.test(kind)) return refuse(original.ok ? 415 : original.status, original);
            return answer(await asIs(original, kind, problem));
        };
        /** A smaller file for those who come later. The note keeps others from doing the same, and from trying it all the time if it fails. */
        const noted = place + "/again", renew = async size => {
            if (renewing.has(place)) return;
            renewing.add(place);
            try {
                if (await cache.match(noted)) return;
                await cache.put(noted, new Response(null, { headers: { "Cache-Control": `public, max-age=${BRIEF}` } }));
                await create(undefined, size);
            } finally { renewing.delete(place); }
        };
        // A cache that has to look somewhere else can call this meanwhile. Whoever is first has won.
        const begin = () => early ??= create();
        const found = await cache?.match(place, begin), before = found?.headers.get(failed);
        if (!found || before) return await (early ?? create(before));
        gone = true;
        early?.catch(() => {});
        const [since, size] = found.headers.get(retry)?.split(" ").map(Number) ?? [];
        if (since < Date.now()) { const rest = renew(size).catch(() => {}); after?.(rest); }
        return answer(found);
    };
}
