import type { ConvertOptions } from "./index.mjs";
import type { ObjectOptions } from "./cloudflare.mjs";

export { Images, Pictures } from "./cloudflare.mjs";
/** For all pictures. `quality` counts for those without one, and so does 75, which Next.js writes by itself. */
export interface PictureOptions extends ObjectOptions, Pick<ConvertOptions, "quality" | "effort" | "colors" | "cpuMs"> {
    /** Without it, each browser gets the smallest format that it shows. */
    format?: ConvertOptions["format"];
    /** How many milliseconds a visitor waits before the picture comes as it is, or "auto", as for kotsubu/serve. By default, visitors always wait. */
    patience?: number | "auto";
}
/** A Worker of OpenNext whose next/image gets its pictures from Kotsubu: `export default withImages(worker)`. Everything else stays the same. */
export function withImages<Site extends { fetch?: unknown }>(site: Site, options?: PictureOptions): Site;
