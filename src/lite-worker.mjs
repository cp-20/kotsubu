import { createAPI } from "./api.mjs";
import { raster } from "./engine/raster.mjs";
import rasterWasm from "./wasm/raster.wasm";

export { KotsubuError, MAX_INPUT_BYTES } from "./errors.mjs";
export const { convert, optimize, metadata, warmUp } = createAPI({
    core: () => raster(rasterWasm),
});
