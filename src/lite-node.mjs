import { createAPI } from "./api.mjs";
import { codec } from "./engine/node.mjs";
import { raster } from "./engine/raster.mjs";

export { KotsubuError, MAX_INPUT_BYTES } from "./errors.mjs";
export const { convert, optimize, metadata, warmUp } = createAPI({
    core: codec("raster", raster),
});
