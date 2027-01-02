import type { ConvertOptions } from "./index.mjs";

/**
 * Kotsubu for <Image> and <Picture> of Astro: `integrations: [kotsubu()]`. These options are for all pictures that don't say something else.
 * `keep`: results of pages on demand stay when the cache has forgotten them. It's `true` on Cloudflare, and the path of a folder with Node.js.
 * While a website is built, `effort` is "small" if you don't say anything else.
 */
export default function kotsubu(options?: Pick<ConvertOptions, "quality" | "effort"> & { keep?: boolean | string }): { name: string; hooks: Record<string, (options: any) => void> };
