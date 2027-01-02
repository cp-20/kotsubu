import { heic } from "../engine/arriving-heic.mjs";
import wasm from "../wasm/heic.wasm";

export default { reads: "heic", arrives: heic, module: "heic", wasm };
