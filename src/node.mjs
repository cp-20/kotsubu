import { createAPI } from "./api.mjs";
import { instantiate } from "./engine/modules.mjs";
import { codec } from "./engine/node.mjs";
import { raster } from "./engine/raster.mjs";
import avifFactory from "./wasm/avif.mjs";
import heicFactory from "./wasm/heic.mjs";

export { KotsubuError, MAX_INPUT_BYTES } from "./errors.mjs";
export const { convert, optimize, metadata, warmUp } = createAPI({
    core: codec("raster", raster),
    avif: codec("avif", wasm => instantiate(avifFactory, wasm)),
    heic: codec("heic", wasm => instantiate(heicFactory, wasm)),
});
