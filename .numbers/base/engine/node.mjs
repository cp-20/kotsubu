import { readFile } from "node:fs/promises";
import { instantiate } from "./instance.mjs";

// Gives a new instance at once if the module is compiled. Otherwise it gives a promise:
// all callers can wait for that one, and then ask again. A module stays compiled when
// its instance goes. With a list of names, `create` gets all of these modules.
export function codec(names, create = instantiate) {
    const compile = async name => WebAssembly.compile(await readFile(new URL("../wasm/" + name + ".wasm", import.meta.url)));
    let wasm, loading;
    async function load() {
        try {
            wasm = await Promise.all([names].flat().map(compile));
        } finally {
            loading = undefined;
        }
    }
    return () => wasm ? create(...wasm) : loading ??= load();
}
