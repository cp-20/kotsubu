// Smaller pictures for a whole website, which stay at their addresses. So none of its pages has to change.
import { KotsubuError } from "../errors.mjs";
import { serve } from "../serve.mjs";
import { life, shared } from "./lifetime.mjs";

// AVIF and WebP files are small already, and would only lose something. Drawings have no pixels.
const NAMES = /\.(?:jpe?g|jfif|png|gif|bmp|tiff?|hei[cf])$/i, KINDS = /^image\/(?:jpe?g|pjpeg|png|gif|bmp|x-ms-bmp|tiff|hei[cf])\s*(?:;|$)/i;
/** What only one visitor has sent, or what is about ours and not about the original */
const own = ["Cookie", "Authorization", "If-None-Match", "If-Modified-Since", "If-Match", "If-Unmodified-Since", "If-Range", "Range"];
/** What doesn't count for another file */
const gone = ["Content-Length", "Content-Encoding", "Content-Range", "Accept-Ranges", "Last-Modified", "Digest", "Content-MD5"];
/** So long a picture stays if its source doesn't say anything that shows a change, in seconds */
const USUAL = 7200, MINUTE = 60;

/** `heavy` for serve(), but no file ever gets larger */
function smaller(heavy) {
    return heavy && Object.assign(async job => {
        const made = await heavy(job);
        if (made && job.size && made.data.length >= job.size) throw new KotsubuError("NOT_SMALLER", "The picture is as small as it gets.");
        return made;
    // The website has answered before serve() begins. So there is nothing that could start meanwhile.
    }, heavy, { soon: undefined });
}

/**
 * `ask` gets an answer of the website as it is. The source is asked for each request, and without what shows who the visitor is. So whoever isn't allowed to see a picture never
 * gets one that somebody else may see, and a changed picture is a new one at once. What the website says about itself is a part of the name in the cache.
 */
export function website(platform, { width = 2048, height = 2048, patience = "auto", onError = (error, request) => console.error(`${request.url} stays as it is:`, error), ...options } = {}) {
    const images = serve({ ...platform, heavy: smaller(platform.heavy), strip: false, onError(error, request) { if (!["NOT_SMALLER", "TOO_SLOW"].includes(error?.code)) onError(error, request); } });
    return async function (request, ask) {
        const { pathname } = new URL(request.url), head = request.method === "HEAD";
        if (!head && request.method !== "GET" || request.headers.has("Range") || !NAMES.test(pathname)) return await ask(request);
        const headers = new Headers(request.headers);
        for (const name of own) headers.delete(name);
        headers.set("Accept", "*/*");
        const open = () => ask(new Request(request.url, { headers, redirect: "manual" }));
        let file = await open();
        const first = file.headers, type = first.get("Content-Type") ?? "", says = first.get("Cache-Control") ?? "", vary = first.get("Vary") ?? "", changed = first.get("Last-Modified");
        const tag = first.get("ETag") ?? (changed && `${changed} ${first.get("Content-Length")}`), ours = file.status === 200 && file.body && KINDS.test(type) && !first.has("Content-Encoding");
        // Without a tag, nothing would show that somebody gets another picture, for example in another language.
        const may = ours && shared(says.replace(/no-cache/g, "")) && !/no-transform/.test(says) && !first.has("Set-Cookie") && !/\*|cookie|authorization/i.test(vary) && (tag || (!says || life(says) > 0) && !vary.replace(/\b(?:accept-encoding|accept|origin)\b(?!-)|[\s,]/gi, ""));
        if (!may || !/image\/(?:avif|webp)/.test(request.headers.get("Accept") ?? "")) {
            // Somebody who has said more about themselves may see something else.
            if (head || own.some(name => request.headers.has(name))) { file.body?.cancel().catch(() => {}); file = await ask(request); }
            if (!may) return file;
            const answer = new Response(file.body, file);
            answer.headers.append("Vary", "Accept");
            return answer;
        }
        let unread = file;
        const source = async () => { const now = unread ?? await open(); unread = undefined; return now.status === 200 ? now : null; };
        const answer = await images(request, { ...options, width, height, patience, source, key: `${request.url} ${tag ?? ""}`, cacheControl: `public, max-age=${tag ? 31_536_000 : life(says) || USUAL}` });
        unread?.body?.cancel().catch(() => {});
        unread = undefined;
        if (!answer.ok && answer.status !== 304) return await ask(request);
        const all = new Headers(first);
        for (const name of gone) all.delete(name);
        for (const name of ["Content-Type", "ETag", "X-Content-Type-Options", "X-Kotsubu-Error"]) if (answer.headers.has(name)) all.set(name, answer.headers.get(name));
        all.append("Vary", "Accept");
        // The smaller file is ready soon.
        if (life(answer.headers.get("Cache-Control")) === MINUTE && !(life(says) < MINUTE && says)) all.set("Cache-Control", `public, max-age=${MINUTE}`);
        // It's no news that an original can't get any smaller.
        if (answer.headers.get("X-Kotsubu-Error") === "NOT_SMALLER") all.delete("X-Kotsubu-Error");
        return new Response(answer.body, { status: answer.status, headers: all });
    };
}
