// JPEG, PNG, GIF and WebP files as WebP: a smaller Worker than with kotsubu/lite
import { createKotsubu } from "./custom-node.mjs";
import jpeg from "./parts/node/read-jpeg.mjs";
import png from "./parts/node/read-png.mjs";
import gif from "./parts/node/read-gif.mjs";
import webp from "./parts/node/read-webp.mjs";
import writer from "./parts/node/write-webp.mjs";

export { accepted } from "./engine/accept.mjs";
export { KotsubuError, MAX_INPUT_BYTES } from "./errors.mjs";
export const { convert, optimize, metadata, placeholder, warmUp } = createKotsubu([jpeg, png, gif, webp, writer]);
