// Pictures of next/image with OpenNext, in a Worker
import { withImages as add } from "./engine/next.mjs";

export { Images } from "./cloudflare.mjs";

const starts = (bytes, text, at = 0) => text.split("").every((letter, i) => bytes[at + i] === letter.charCodeAt(0));
const type = bytes => starts(bytes, "RIFF") ? "image/webp" : starts(bytes, "ftyp", 4) ? "image/avif" : starts(bytes, "PNG", 1) ? "image/png" : starts(bytes, "GIF") ? "image/gif" : "image/jpeg";

/** What OpenNext needs for its answer, without changing the picture. Without this binding, it does the same, but complains about it each time. */
const same = {
    input(body) {
        const all = {
            transform: () => all,
            async output() {
                const reader = body.getReader(), { value = new Uint8Array } = await reader.read();
                return {
                    contentType: () => type(value),
                    image: () => new ReadableStream({
                        start(to) { to.enqueue(value); },
                        async pull(to) { const { done, value } = await reader.read(); if (done) to.close(); else to.enqueue(value); },
                        cancel: reason => reader.cancel(reason),
                    }),
                };
            },
        };
        return all;
    },
};

/** The Worker of OpenNext, with pictures of Kotsubu */
export const withImages = (site, options) => add(site, { original: (request, env, context) => site.fetch(request, { ...env, IMAGES: same }, context) }, options);
