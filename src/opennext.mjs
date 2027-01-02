// Pictures of next/image with OpenNext, in a Worker
import { withImages as add } from "./frameworks/next.mjs";

export { Images, Pictures } from "./cloudflare.mjs";

/**
 * What OpenNext needs for its answer, without changing the picture. It asks for the type that it has found if the browser says nothing. The stream goes on as it
 * is: with code of ours in between, one of 1.2 MB comes in 300 pieces, and takes longer than everything else.
 */
const same = {
    input(body) {
        const all = { transform: () => all, output: async ({ format }) => ({ contentType: () => format, image: () => body }) };
        return all;
    },
};

/** The Worker of OpenNext, with pictures of Kotsubu */
export const withImages = (site, options) => add(site, { original: (request, env, context) => site.fetch(request, { ...env, IMAGES: same }, context), hidden: ["Accept"] }, options);
