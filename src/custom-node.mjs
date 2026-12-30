import { compose } from "./engine/compose.mjs";
import { instantiate } from "./engine/instance.mjs";
import { joined } from "./engine/links.mjs";
import { codec } from "./engine/node.mjs";

export { KotsubuError, MAX_INPUT_BYTES } from "./errors.mjs";
export const createKotsubu = parts => compose(parts, parts => {
    let make;
    return codec(["core", ...parts.map(({ file }) => file)], (core, ...parts) => (make ??= joined(core, parts))());
}, ({ file, imports }) => codec(file, wasm => instantiate(wasm, imports)));
