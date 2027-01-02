// Kotsubu with the formats that somebody chooses. Only these get into a Worker.
import { create } from "./engine/worker.mjs";
import { createPlaceholder } from "./engine/placeholder.mjs";
import { kotsubuOf } from "./serve/kotsubu.mjs";

export { accepted } from "./engine/accept.mjs";
export { KotsubuError, MAX_INPUT_BYTES } from "./errors.mjs";
export const Kotsubu = /* @__PURE__ */ kotsubuOf(undefined, parts => { const kotsubu = create(parts); return { ...kotsubu, placeholder: createPlaceholder(kotsubu) }; });
