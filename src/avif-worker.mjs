// JPEG, PNG and WebP files as AVIF: a smaller Worker than with kotsubu/lite
import { create } from "./engine/worker.mjs";
import jpeg from "./parts/read-jpeg.mjs";
import png from "./parts/read-png.mjs";
import webp from "./parts/read-webp.mjs";
import writer from "./parts/write-avif.mjs";
import { kotsubuOf } from "./serve/kotsubu.mjs";

export { accepted } from "./engine/accept.mjs";
export { KotsubuError, MAX_INPUT_BYTES } from "./errors.mjs";
const parts = [jpeg, png, webp, writer], kotsubu = create(parts);
export const { convert, optimize, metadata, warmUp } = kotsubu;
// A placeholder is a WebP file, so there is none here. Without the note, bundlers would keep this in every Worker.
export const Kotsubu = /* @__PURE__ */ kotsubuOf(parts, () => kotsubu);
