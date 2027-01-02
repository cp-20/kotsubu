import type { ConvertOptions } from "./index.mjs";

export { Images, Pictures } from "./cloudflare.mjs";
/** For all pictures. `quality` counts for those without one, and so does 75, which Next.js writes by itself. */
export interface PictureOptions extends Pick<ConvertOptions, "quality" | "effort"> {
    /** Results stay when the cache has forgotten them, so nobody waits for the same picture again. */
    keep?: boolean;
}
/** A Worker of OpenNext whose next/image gets its pictures from Kotsubu: `export default withImages(worker)`. Everything else stays the same. */
export function withImages<Site extends { fetch?: unknown }>(site: Site, options?: PictureOptions): Site;
