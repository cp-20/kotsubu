import { createAPI } from "./api.mjs";
import { instantiate } from "./engine/instance.mjs";
import { jumps } from "./engine/jumps.mjs";
import { codec } from "./engine/node.mjs";

export { KotsubuError, MAX_INPUT_BYTES } from "./errors.mjs";
export const { convert, optimize, metadata, warmUp } = createAPI({
    core: codec("raster"),
    avif: codec("avif", wasm => instantiate(wasm, jumps)),
    heic: codec("heic"),
});
