import type { ConvertOptions } from "./index.mjs";

/**
 * Kotsubu for <Image> and <Picture> of Astro: `integrations: [kotsubu()]`. These options are for all pictures that don't say something else.
 * `patience` is that of kotsubu/serve, for pages on demand. By default, visitors always wait for the smaller file.
 * `store` keeps the results of pages on demand: `true` on Cloudflare, and the path of a folder with Node.js.
 * While a website is built, `effort` is "small", and elsewhere the one of kotsubu/serve.
 */
export default function kotsubu(options?: Pick<ConvertOptions, "quality" | "effort" | "colors"> & { patience?: number | "auto"; store?: boolean | string | { bytes?: number; rows?: number } }): { name: string; hooks: Record<string, (options: any) => void> };
