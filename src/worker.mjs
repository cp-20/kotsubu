import { createAPI } from "./api.mjs";
import { instantiate } from "./engine/modules.mjs";
import { raster } from "./engine/raster.mjs";
import rasterWasm from "./wasm/raster.wasm";
import avifFactory from "./wasm/avif.mjs";
import avif from "./wasm/avif.wasm";
import heicFactory from "./wasm/heic.mjs";
import heic from "./wasm/heic.wasm";

export { KotsubuError, MAX_INPUT_BYTES } from "./errors.mjs";
export const { convert, optimize, metadata, warmUp } = createAPI({
    core: () => raster(rasterWasm),
    avif: () => instantiate(avifFactory, avif),
    heic: () => instantiate(heicFactory, heic),
});
