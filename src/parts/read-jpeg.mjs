import { jpeg } from "../engine/arriving-jpeg.mjs";
import wasm from "../wasm/read-jpeg.wasm";

export default { reads: "jpeg", arrives: jpeg, wasm };
