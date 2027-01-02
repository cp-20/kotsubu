import type * as Some from "./custom.mjs";
import type { Kotsubu as Full } from "./index.mjs";

export { accepted, KotsubuError, MAX_INPUT_BYTES } from "./index.mjs";
export type * from "./custom.mjs";
/** `new Kotsubu(cloudflare())` or `new Kotsubu(node())`, with the formats of this entry */
export type Kotsubu = Full<"avif">;
export const Kotsubu: new (provider?: Some.Provider, options?: Some.KotsubuOptions) => Kotsubu;
declare const api: Kotsubu;
/** Encode as AVIF even when it increases the file size. JPEG, PNG and WebP files can be read, and BMP files. */
export const convert: typeof api.convert;
/** Pick the smallest acceptable representation. */
export const optimize: typeof api.optimize;
/** Inspect source and fitted dimensions. */
export const metadata: typeof api.metadata;
/** Convert a few pictures so that later calls find compiled code. Call it once in the global scope of a Worker. */
export function warmUp(options?: Some.WarmUpOptions<"avif">): Promise<void>;
