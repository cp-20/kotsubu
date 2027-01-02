// JPEG, PNG, GIF and WebP files as WebP: a smaller Worker than with kotsubu/lite
import { create } from "./engine/node.mjs";
import jpeg from "./parts/node/read-jpeg.mjs";
import png from "./parts/node/read-png.mjs";
import gif from "./parts/node/read-gif.mjs";
import webp from "./parts/node/read-webp.mjs";
import writer from "./parts/node/write-webp.mjs";
import { createPlaceholder } from "./engine/placeholder.mjs";
import { kotsubuOf } from "./serve/kotsubu.mjs";

export { accepted } from "./engine/accept.mjs";
export { KotsubuError, MAX_INPUT_BYTES } from "./errors.mjs";
const parts = [jpeg, png, gif, webp, writer], kotsubu = create(parts), all = () => ({ ...kotsubu, placeholder: createPlaceholder(kotsubu) });
export const { convert, optimize, metadata, warmUp } = kotsubu;
// Without these notes, bundlers would keep both in every Worker.
export const placeholder = /* @__PURE__ */ createPlaceholder(kotsubu);
export const Kotsubu = /* @__PURE__ */ kotsubuOf(parts, all);
