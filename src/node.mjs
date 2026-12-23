import { createAPI } from "./api.mjs";
import { codec } from "./engine/node.mjs";
import rasterFactory from "./wasm/raster.mjs";

import avifFactory from "./wasm/avif.mjs";
import heicFactory from "./wasm/heic.mjs";

export { KotsubuError, MAX_INPUT_BYTES } from "./errors.mjs";
export const { convert, optimize, metadata, warmUp } = createAPI({
    core: codec("raster", rasterFactory),
    rare: codec("rare"),
    avif: codec("avif", avifFactory),
    heic: codec("heic", heicFactory),
});
