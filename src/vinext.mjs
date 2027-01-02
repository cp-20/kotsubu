// Pictures of next/image with vinext, in a Worker
import { picture, withImages as add } from "./frameworks/next.mjs";

export { Images, Pictures } from "./cloudflare.mjs";

const text = new TextDecoder();

/**
 * The picture as vinext answers with it if there is no imagesOptimizer(). vinext reads each answer piece by piece, for after(), and for a file of 1.2 MB that takes
 * longer than everything else. So it gets a short name instead of the file, and when it answers with this name, the file takes its place.
 */
async function original(site, request, env, context) {
    const files = new Map(), ASSETS = env?.ASSETS && {
        async fetch(...asked) {
            const file = await env.ASSETS.fetch(...asked);
            if (!picture(file)) return file;
            const name = crypto.randomUUID(), headers = new Headers(file.headers);
            headers.delete("Content-Length");
            files.set(name, file);
            return new Response(name, { status: file.status, headers });
        },
    };
    const answer = await site.fetch(request, ASSETS ? { ...env, ASSETS } : env, context);
    if (!files.size) return answer;
    const body = picture(answer) ? await answer.arrayBuffer() : answer.body, name = body?.byteLength === 36 ? text.decode(body) : undefined, file = files.get(name);
    for (const [other, { body }] of files) if (other !== name) body.cancel().catch(() => {});
    if (!file) return new Response(body, answer);
    const headers = new Headers(answer.headers), length = file.headers.get("Content-Length");
    if (length) headers.set("Content-Length", length);
    return new Response(file.body, { headers });
}

/** The handler of vinext, with pictures of Kotsubu */
export const withImages = (site, options) => add(site, { original: (...asked) => original(site, ...asked), always: true }, options);
