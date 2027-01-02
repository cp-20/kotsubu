import type { Kotsubu } from "./custom.mjs";
import type * as Full from "./index.mjs";

export { accepted, KotsubuError, MAX_INPUT_BYTES } from "./index.mjs";
export type * from "./custom.mjs";
declare const api: Kotsubu<"webp">;
/** Encode as WebP even when it increases the file size. JPEG, PNG, GIF and WebP files can be read, and BMP files. */
export const convert: typeof api.convert;
/** Pick the smallest acceptable representation. */
export const optimize: typeof api.optimize;
/** Inspect source and fitted dimensions. */
export const metadata: typeof api.metadata;
/** What a page can show until the picture is there: a tiny blurred picture that fits into the HTML, and the average color. */
export function placeholder(input: Full.ImageInput, options?: Full.PlaceholderOptions): Promise<Full.Placeholder>;
/** Convert a few pictures so that later calls find compiled code. Call it once in the global scope of a Worker. */
export const warmUp: typeof api.warmUp;
