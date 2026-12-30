// The common module (core.wasm) and those for some formats share one memory, see native/parts.mjs. The common one calls the
// others through JavaScript functions, which make an instance at the first call. There are only a few such calls for a picture, or for a row of a WebP file.
// The other direction is busy, so there the instances call each other without JavaScript.
import { KotsubuError } from "../errors.mjs";
import { instantiate } from "./instance.mjs";

const functions = list => list.filter(({ kind }) => kind === "function").map(({ name }) => name);

/** A function that makes an instance of the common module, with these parts */
export function joined(core, parts) {
    const owners = new Map(), needs = new Map(parts.map(part => [part, WebAssembly.Module.imports(part).map(({ name }) => name)]));
    for (const part of parts) for (const name of functions(WebAssembly.Module.exports(part))) owners.set(name, part);
    const wanted = functions(WebAssembly.Module.imports(core));
    return () => {
        const open = new Map();
        let common;
        function exportsOf(name) {
            const part = owners.get(name);
            // This leaves the common module in the middle of its work, so nobody uses it again. See modules.mjs.
            if (!part) throw new KotsubuError("UNSUPPORTED_FORMAT", "Something inside of this file, or this output for it, needs a part of kotsubu that is missing here.");
            if (!open.has(part)) open.set(part, new WebAssembly.Instance(part, {
                env: Object.fromEntries(needs.get(part).map(name => [name, common()[name] ?? later(name)])),
            }).exports);
            return open.get(part);
        }
        // Any number of arguments would take a microsecond for each of the first calls, and a WebP file needs 200. No function
        // has more than these, and WebAssembly ignores those that are too many.
        const later = name => {
            let call;
            return (a, b, c, d, e, f, g, h) => (call ??= exportsOf(name)[name])(a, b, c, d, e, f, g, h);
        };
        const module = instantiate(core, (_, exports) => {
            common = exports;
            return { env: Object.fromEntries(wanted.map(name => [name, later(name)])) };
        });
        // JavaScript calls a few functions of the parts, too. Tests also use a common module that has everything.
        for (const name of owners.keys()) module["_" + name] ??= later(name);
        return module;
    };
}
