import { readFileSync } from "node:fs";
import { basename, join } from "node:path";
import { worker } from "../scripts/workerd.mjs";

// A separate, untimed Worker observes exported linear memories. Remember
// only the newest instance for each compiled module. A snapshot sums those
// capacities, so a module dropped by application code may still be counted.
// No global mutation and no probe in the timed bundles.
const probe = `
const observedMemories = new Map();
const nativeWasm = globalThis.WebAssembly;
function observeInstance(module, instance) {
    // The modules for the formats of Kotsubu use the memory of its common module.
    if (nativeWasm.Module.imports(module).some(({ kind }) => kind === "memory")) return instance;
    const memory = Object.values(instance.exports).find(m => m instanceof nativeWasm.Memory);
    if (!memory) throw new Error("A measured codec must export its linear memory");
    observedMemories.set(module, memory);
    return instance;
}
const WebAssembly = Object.create(nativeWasm, {
    Instance: { value: class extends nativeWasm.Instance {
        constructor(module, imports) {
            super(module, imports);
            observeInstance(module, this);
        }
    }},
    instantiate: { value: async (module, imports) => {
        const instance = await nativeWasm.instantiate(module, imports);
        return observeInstance(module, instance);
    }},
});
export function measuredBytes() {
    let bytes = 0;
    for (const memory of observedMemories.values()) bytes += memory.buffer.byteLength;
    return bytes;
}
`;

export function memoryWorker(build) {
    const [main, ...wasm] = build.modules;
    const entry = {
        type: "ESModule",
        path: join(build.root, "probe.mjs"),
        contents: `import app, { measuredBytes } from "./${basename(main.path)}";
            export default {
                async fetch(request) {
                    const response = await app.fetch(request);
                    response.headers.set("x-linear-bytes", measuredBytes());
                    return response;
                }
            };`,
    };
    const measured = { ...main, contents: probe + readFileSync(main.path, "utf8") };
    return worker({ root: build.root, modules: [entry, measured, ...wasm] });
}
