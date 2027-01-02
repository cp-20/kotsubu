import { compose } from "./compose.mjs";
import { instantiate } from "./instance.mjs";
import { joined } from "./links.mjs";

// For all that has to load its modules: `compile` gives one of them by its name, later. The function that it returns gives a new instance at once if the module
// is compiled. Otherwise it gives a promise: all callers can wait for that one, and then ask again. A module stays compiled when
// its instance goes. With a list of names, `create` gets all of these modules.
export const loading = compile => (names, create = instantiate) => {
    let wasm, coming;
    async function load() {
        try {
            wasm = await Promise.all([names].flat().map(compile));
        } finally {
            coming = undefined;
        }
    }
    return () => wasm ? create(...wasm) : coming ??= load();
};

/** createKotsubu() for these modules. `share` is only for threads, see share.mjs. */
export const creating = codec => (parts, share) => compose(parts, parts => {
    let make;
    return codec(["core", ...parts.map(({ file }) => file)], (core, ...parts) => (make ??= joined(core, parts))());
}, ({ file }) => codec(file), share);
