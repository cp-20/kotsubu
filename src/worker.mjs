import { createAPI } from "./api.mjs";
import { instantiate } from "./engine/instance.mjs";
import { jumps } from "./engine/jumps.mjs";
import raster from "./wasm/raster.wasm";
import avifWrite from "./wasm/avif-write.wasm";
import avifRead from "./wasm/avif-read.wasm";
import avifLibrary from "./wasm/avif-library.wasm";
import heic from "./wasm/heic.wasm";

export { KotsubuError, MAX_INPUT_BYTES } from "./errors.mjs";
export const { convert, optimize, metadata, warmUp } = createAPI({
    core: () => instantiate(raster),
    avif: () => instantiate(avifWrite),
    avifRead: () => instantiate(avifRead),
    avifLibrary: () => instantiate(avifLibrary, jumps),
    heic: () => instantiate(heic),
});
