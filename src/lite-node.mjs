import { createAPI } from "./api.mjs";
import { codec } from "./engine/node.mjs";
import rasterFactory from "./wasm/raster.mjs";

export { KotsubuError, MAX_INPUT_BYTES } from "./errors.mjs";
export const { convert, optimize, metadata } = createAPI({
    core: codec("raster", rasterFactory),
});
