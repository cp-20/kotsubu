import { readFile } from "node:fs/promises";
import { instantiate } from "./modules.mjs";

// Reuse compiled modules even if we release the instance and its linear memory.
export function codec(name, factory) {
    const url = new URL("../wasm/" + name + ".wasm", import.meta.url);
    let compiled;
    return async function load() {
        compiled ??= readFile(url).then(bytes => WebAssembly.compile(bytes));
        let wasm;
        try {
            wasm = await compiled;
        } catch (error) {
            compiled = undefined;
            throw error;
        }
        return factory ? instantiate(factory, wasm) : new WebAssembly.Instance(wasm).exports;
    };
}
