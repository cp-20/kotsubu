// The address /_next/image of Next.js, for everything that runs it on Cloudflare
import { patiently } from "../engine/options.mjs";
import { cloudflare } from "../providers/cloudflare/provider.mjs";
import { check } from "../serve/known.mjs";
import { inside } from "../serve/kotsubu.mjs";
import { Kotsubu } from "../worker.mjs";

/** A file of a picture. A drawing isn't made of pixels, and everything else is an answer that says what is wrong. */
export const picture = file => file.ok && file.body && /^image\/(?!svg)/.test(file.headers.get("Content-Type") ?? "");

/**
 * `site` with pictures of Kotsubu. `original` asks it for a picture as it is, so that it checks the address, and knows which other websites are allowed.
 * It doesn't see the headers `hidden`. With `always`, it does that for every request, and not only for those without a file in the cache: somebody may have to be
 * allowed to see a picture.
 */
export function withImages(site, { original, always, hidden = [] }, options = {}) {
    check(options, ["quality", "effort", "keep"]);
    const { keep, quality, effort } = options, images = inside(new Kotsubu(cloudflare({ keep }))).answer;
    return {
        ...site,
        async fetch(request, env, context) {
            const { pathname, searchParams } = new URL(request.url), w = Number(searchParams.get("w")), q = Number(searchParams.get("q"));
            if (!/\/_(?:next|vinext)\/image\/?$/.test(pathname)) return await site.fetch(request, env, context);
            // Whatever asks for a part of a file or for a newer one is about ours, and not about the original.
            const headers = new Headers(request.headers);
            for (const name of ["If-None-Match", "If-Modified-Since", "If-Match", "If-Unmodified-Since", "If-Range", "Range", ...hidden]) headers.delete(name);
            let other, before;
            async function open() {
                const file = before ?? await original(new Request(request, { method: "GET", headers }), env, context);
                before = undefined;
                if (!picture(file)) { other = file; return null; }
                // So long files stay in Next.js without this header: the default of minimumCacheTTL.
                return file.headers.has("Cache-Control") ? file : new Response(file.body, { headers: { ...Object.fromEntries(file.headers), "Cache-Control": "public, max-age=14400" } });
            }
            if (always) { before = await open(); if (other) return other; }
            const answer = await images(request, { ...patiently({ ...effort && { effort } }), open, key: request.url, ...w > 0 && { width: w }, quality: q && q !== 75 ? q : quality ?? "auto" });
            before?.body.cancel().catch(() => {});
            // What goes on after the answer needs another one.
            before = undefined;
            // Another try can fail while the first one still succeeds.
            return answer.ok || answer.status === 304 ? answer : other ?? answer;
        },
    };
}
