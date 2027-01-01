// JPEG, PNG and WebP files as AVIF: a smaller Worker than with kotsubu/lite
import { createKotsubu } from "./custom-worker.mjs";
import jpeg from "./parts/read-jpeg.mjs";
import png from "./parts/read-png.mjs";
import webp from "./parts/read-webp.mjs";
import writer from "./parts/write-avif.mjs";

export { accepted } from "./engine/accept.mjs";
export { KotsubuError, MAX_INPUT_BYTES } from "./errors.mjs";
export const { convert, optimize, metadata, warmUp } = createKotsubu([jpeg, png, webp, writer]);
