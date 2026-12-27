import { readFile } from "node:fs/promises";
import { instantiate } from "./instance.mjs";

// Gives a new instance at once if the module is compiled. Otherwise it gives a promise:
// all callers can wait for that one, and then ask again. A module stays compiled when
// its instance goes.
export function codec(name, create = instantiate) {
    const url = new URL("../wasm/" + name + ".wasm", import.meta.url);
    let wasm, loading;
    async function load() {
        try {
            wasm = await WebAssembly.compile(await readFile(url));
        } finally {
            loading = undefined;
        }
    }
    return () => wasm ? create(wasm) : loading ??= load();
}
