// The modules for Workers, which are there from the start. Only what somebody imports gets into a Worker. So nothing here may import the parts:
// Wrangler uploads every module that some file names, used or not.
import { compose } from "./compose.mjs";
import { instantiate } from "./instance.mjs";
import { joined } from "./links.mjs";
import core from "../wasm/core.wasm";

export const create = parts => compose(parts, parts => joined(core, parts.map(({ wasm }) => wasm)), ({ wasm }) => () => instantiate(wasm));
