// Only what somebody imports gets into a Worker. So nothing here may import the parts, not even to export them again:
// Wrangler uploads every module that some file names, used or not.
import { compose } from "./engine/compose.mjs";
import { instantiate } from "./engine/instance.mjs";
import { joined } from "./engine/links.mjs";
import core from "./wasm/core.wasm";

export { accepted } from "./engine/accept.mjs";
export { createPlaceholder } from "./engine/placeholder.mjs";
export { KotsubuError, MAX_INPUT_BYTES } from "./errors.mjs";
export const createKotsubu = parts => compose(parts,
    parts => joined(core, parts.map(({ wasm }) => wasm)),
    ({ wasm }) => () => instantiate(wasm));
