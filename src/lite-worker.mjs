import { createKotsubu } from "./custom-worker.mjs";
import lite from "./parts/lite.mjs";

export { KotsubuError, MAX_INPUT_BYTES } from "./errors.mjs";
export const { convert, optimize, metadata, warmUp } = createKotsubu(lite);
