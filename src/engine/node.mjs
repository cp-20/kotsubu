import { readFile } from "node:fs/promises";
import { instantiate } from "./modules.mjs";

// Reuse compiled modules even if we release the instance and its linear memory.
// Buffered conversions can wait for the same instance. A stream keeps one
// between reads, so it can only share the compilation.
export function codec(name, factory) {
    const url = new URL("../wasm/" + name + ".wasm", import.meta.url);
    let compiled, pending;
    async function load() {
        compiled ??= readFile(url).then(bytes => WebAssembly.compile(bytes));
        let wasm;
        try {
            wasm = await compiled;
        } catch (error) {
            compiled = undefined;
            throw error;
        }
        return instantiate(factory, wasm);
    }
    return async separate => {
        if (separate) return load();
        // Only the first caller can put a new instance in the pool. The
        // others check the pool again, in case it has already been retired.
        if (pending) {
            await pending;
            return;
        }
        pending = load();
        try {
            return await pending;
        } finally {
            pending = undefined;
        }
    };
}
