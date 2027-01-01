// JPEG, PNG and WebP files as AVIF: a smaller Worker than with kotsubu/lite
import { createKotsubu } from "./custom-node.mjs";
import jpeg from "./parts/node/read-jpeg.mjs";
import png from "./parts/node/read-png.mjs";
import webp from "./parts/node/read-webp.mjs";
import writer from "./parts/node/write-avif.mjs";

export { accepted } from "./engine/accept.mjs";
export { KotsubuError, MAX_INPUT_BYTES } from "./errors.mjs";
export const { convert, optimize, metadata, warmUp } = createKotsubu([jpeg, png, webp, writer]);
