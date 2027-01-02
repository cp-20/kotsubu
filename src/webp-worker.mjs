// JPEG, PNG, GIF and WebP files as WebP: a smaller Worker than with kotsubu/lite
import { createKotsubu } from "./custom-worker.mjs";
import jpeg from "./parts/read-jpeg.mjs";
import png from "./parts/read-png.mjs";
import gif from "./parts/read-gif.mjs";
import webp from "./parts/read-webp.mjs";
import writer from "./parts/write-webp.mjs";

export { accepted } from "./engine/accept.mjs";
export { KotsubuError, MAX_INPUT_BYTES } from "./errors.mjs";
export const { convert, optimize, metadata, placeholder, warmUp } = createKotsubu([jpeg, png, gif, webp, writer]);
