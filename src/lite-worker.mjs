import { createAPI } from "./api.mjs";
import { instantiate } from "./engine/instance.mjs";
import raster from "./wasm/raster.wasm";

export { KotsubuError, MAX_INPUT_BYTES } from "./errors.mjs";
export const { convert, optimize, metadata, warmUp } = createAPI({
    core: () => instantiate(raster),
});
