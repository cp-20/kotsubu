import type * as Here from "./index.mjs";

export { KotsubuError, MAX_INPUT_BYTES, accepted } from "./index.mjs";
export type * from "./index.mjs";
/**
 * The same functions as in "kotsubu", for web pages. They work in threads, so the page never stops, and up to four of them decode a photo of an iPhone together. These start
 * when somebody needs them, and end after 30 seconds without work. If a page can't have any, for example because of its Content-Security-Policy, it does the work itself.
 */
export const convert: typeof Here.convert, optimize: typeof Here.optimize, metadata: typeof Here.metadata, placeholder: typeof Here.placeholder, warmUp: typeof Here.warmUp;
