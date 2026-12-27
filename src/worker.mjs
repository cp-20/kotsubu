import { createAPI } from "./api.mjs";
import { instantiate } from "./engine/instance.mjs";
import { jumps } from "./engine/jumps.mjs";
import raster from "./wasm/raster.wasm";
import avif from "./wasm/avif.wasm";
import heic from "./wasm/heic.wasm";

export { KotsubuError, MAX_INPUT_BYTES } from "./errors.mjs";
export const { convert, optimize, metadata, warmUp } = createAPI({
    core: () => instantiate(raster),
    avif: () => instantiate(avif, jumps),
    heic: () => instantiate(heic),
});
