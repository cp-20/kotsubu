import type { ConvertOptions } from "./index.mjs";

/**
 * Kotsubu for <Image> and <Picture> of Astro: `integrations: [kotsubu()]`. These options are for all pictures that don't say something else.
 * `patience` is that of kotsubu/serve, for pages on demand. By default, visitors always wait for the smaller file.
 * While a website is built, `effort` is "small", and elsewhere the one of kotsubu/serve.
 */
export default function kotsubu(options?: Pick<ConvertOptions, "quality" | "effort" | "colors"> & { patience?: number | "auto" }): { name: string; hooks: Record<string, (options: any) => void> };
