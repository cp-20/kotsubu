import { createKotsubu } from "./custom-node.mjs";
import lite from "./parts/node/lite.mjs";
import { createPlaceholder } from "./engine/placeholder.mjs";

export { accepted } from "./engine/accept.mjs";
export { KotsubuError, MAX_INPUT_BYTES } from "./errors.mjs";
const kotsubu = createKotsubu(lite);
export const { convert, optimize, metadata, warmUp } = kotsubu;
// Without this note, bundlers would keep it in every Worker.
export const placeholder = /* @__PURE__ */ createPlaceholder(kotsubu);
