import { create } from "./engine/node.mjs";
import lite from "./parts/node/lite.mjs";
import { createPlaceholder } from "./engine/placeholder.mjs";
import { kotsubuOf } from "./serve/kotsubu.mjs";

export { accepted } from "./engine/accept.mjs";
export { KotsubuError, MAX_INPUT_BYTES } from "./errors.mjs";
const parts = lite, kotsubu = create(parts), all = () => ({ ...kotsubu, placeholder: createPlaceholder(kotsubu) });
export const { convert, optimize, metadata, warmUp } = kotsubu;
// Without these notes, bundlers would keep both in every Worker.
export const placeholder = /* @__PURE__ */ createPlaceholder(kotsubu);
export const Kotsubu = /* @__PURE__ */ kotsubuOf(parts, all);
