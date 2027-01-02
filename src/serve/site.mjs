// The pictures of a website at the addresses that they have already. So none of its pages has to change.
import { life, shared } from "./lifetime.mjs";
import { FAILED } from "./notes.mjs";

// AVIF and WebP files are small already, and would only lose something. Drawings have no pixels.
const NAMES = /\.(?:jpe?g|jfif|png|gif|bmp|tiff?)$/i, KINDS = /^image\/(?:jpe?g|pjpeg|png|gif|bmp|x-ms-bmp|tiff)\s*(?:;|$)/i;
/** What only one visitor has sent, or what is about ours and not about the original */
const own = ["Cookie", "Authorization", "If-None-Match", "If-Modified-Since", "If-Match", "If-Unmodified-Since", "If-Range", "Range"];
/** What doesn't count for another file */
const gone = ["Content-Length", "Content-Encoding", "Content-Range", "Accept-Ranges", "Last-Modified", "Digest", "Content-MD5"];
/** So long a picture stays if its source doesn't say anything that shows a change, in seconds */
const USUAL = 7200, MINUTE = 60, YEAR = 31_536_000;
const end = file => { file?.body?.cancel().catch(() => {}); };

/** What shows that an original has changed, or nothing */
export const tagOf = headers => { const changed = headers.get("Last-Modified"); return headers.get("ETag") ?? (changed ? `${changed} ${headers.get("Content-Length")}` : undefined); };
/** If everybody who asks for this gets the same */
export const common = headers => !headers.has("Set-Cookie") && !/\*|cookie|authorization/i.test(headers.get("Vary") ?? "") && !/no-store|private/.test(headers.get("Cache-Control") ?? "");

/**
 * `ask` gets an answer of the website as it is. It's asked for each request, and without what shows who the visitor is. So whoever isn't allowed to see a picture never
 * gets one that somebody else may see, and a changed picture is a new one at once. What the website says about itself is a part of the name in the cache.
 */
export async function site(answer, ask, request, options) {
    const { pathname } = new URL(request.url), head = request.method === "HEAD";
    if (!head && request.method !== "GET" || request.headers.has("Range") || !NAMES.test(pathname)) return await ask(request);
    const headers = new Headers(request.headers);
    for (const name of own) headers.delete(name);
    headers.set("Accept", "*/*");
    const plain = () => ask(new Request(request.url, { headers, redirect: "manual" }));
    let file = await plain();
    const first = file.headers, says = first.get("Cache-Control") ?? "", tag = tagOf(first), vary = first.get("Vary") ?? "", ours = file.status === 200 && file.body && KINDS.test(first.get("Content-Type") ?? "") && !first.has("Content-Encoding");
    // Without a tag, nothing would show that somebody gets another picture, for example in another language.
    const may = ours && common(first) && !/no-transform/.test(says) && (tag || (!says || shared(says) && life(says) > 0) && !vary.replace(/\b(?:accept-encoding|accept|origin)\b(?!-)|[\s,]/gi, ""));
    if (!may || !options.format && !/image\/(?:avif|webp)/.test(request.headers.get("Accept") ?? "")) {
        // Somebody who has said more about themselves may see something else.
        if (head || own.some(name => request.headers.has(name))) { end(file); file = await ask(request); }
        if (!may) return file;
        const same = new Response(file.body, file);
        same.headers.append("Vary", "Accept");
        return same;
    }
    let unread = file;
    const open = async () => { const now = unread ?? await plain(); unread = undefined; return now.status === 200 ? now : null; };
    const made = await answer(request, { width: 2048, height: 2048, ...options, open, key: [request.url, tag ?? ""], smaller: true, cacheControl: `public, max-age=${tag ? YEAR : life(says) || USUAL}` });
    end(unread);
    unread = undefined;
    if (!made.ok && made.status !== 304) return await ask(request);
    const all = new Headers(first), problem = made.headers.get(FAILED);
    for (const name of gone) all.delete(name);
    for (const name of ["Content-Type", "ETag", "X-Content-Type-Options", "Accept-CH"]) if (made.headers.has(name)) all.set(name, made.headers.get(name));
    // It's no news that an original can't get any smaller.
    if (problem && problem !== "NOT_SMALLER") all.set(FAILED, problem);
    all.append("Vary", made.headers.get("Vary") ?? "Accept");
    // The smaller file is ready soon.
    if (life(made.headers.get("Cache-Control")) === MINUTE && !(life(says) < MINUTE && says)) all.set("Cache-Control", `public, max-age=${MINUTE}`);
    return new Response(made.body, { status: made.status, headers: all });
}

/**
 * A picture that a function gives, for somebody who says who they are. Perhaps others get another one, or none. So the function runs each time, and only whoever gets the
 * same original from it gets the same result.
 */
export async function personal(answer, give, request, options) {
    const file = await give(), says = file.headers.get("Cache-Control"), tag = tagOf(file.headers);
    let unread = file;
    const open = async () => { const now = unread ?? await give(); unread = undefined; return now; }, same = tag && common(file.headers);
    const made = await answer(request, { ...options, open, key: same ? [request.url, tag] : undefined, cacheControl: same ? `public, max-age=${YEAR}` : says ?? "private, no-cache" });
    end(unread);
    if (!same || !made.ok && made.status !== 304) return made;
    const mine = new Response(made.body, made);
    mine.headers.set("Cache-Control", life(made.headers.get("Cache-Control")) === MINUTE ? "private, max-age=60" : says ?? "private, no-cache");
    return mine;
}
