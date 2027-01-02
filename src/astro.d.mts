import type { ConvertOptions } from "./index.mjs";

/**
 * Kotsubu for <Image> and <Picture> of Astro: `integrations: [kotsubu()]`. These options are for all pictures that don't say something else.
 * While a website is built, `effort` is "small", and elsewhere the one of kotsubu/serve.
 */
export default function kotsubu(options?: Pick<ConvertOptions, "quality" | "effort" | "colors">): { name: string; hooks: Record<string, (options: any) => void> };
