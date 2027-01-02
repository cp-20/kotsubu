// Pictures of next/image with vinext, in a Worker
import { withImages as add } from "./engine/next.mjs";

export { Images } from "./cloudflare.mjs";

/** The handler of vinext, with pictures of Kotsubu. Without imagesOptimizer(), vinext answers with each picture as it is. */
export const withImages = (site, options) => add(site, { original: (...request) => site.fetch(...request), always: true }, options);
