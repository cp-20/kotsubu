// The edge runtime of Next.js takes a WebAssembly module only with `?module` behind its name, and Node.js or workerd without a bundler don't take that. So all files for
// Workers that lead to such a module are in the package a second time, and differ only in their imports.
import { posix } from "node:path";

const imports = /(\bfrom\s+|\bimport\s+|\bimport\()"(\.[^"]+)"/g;

/** `text` gives the content of a file in dist/. From these entries on, all copies and their contents. */
export function edge(entries, text) {
    const leads = new Map();
    /** If a file imports WebAssembly, or a file that does. All imports count, so that no copy can be missing. */
    function look(file) {
        if (leads.has(file)) return leads.get(file);
        leads.set(file, false);
        const all = [...text(file).matchAll(imports)].map(([, , name]) => posix.join(posix.dirname(file), name));
        const own = all.map(name => name.endsWith(".wasm") || look(name)).some(Boolean);
        leads.set(file, own);
        return own;
    }
    entries.forEach(look);
    return new Map([...leads].filter(([, own]) => own).map(([file]) => ["edge/" + file, text(file).replace(imports, (all, before, name) => {
        const target = posix.join(posix.dirname(file), name), to = leads.get(target) ? "edge/" + target : target, path = posix.relative(posix.dirname("edge/" + file), to);
        return `${before}"${path.startsWith(".") ? path : "./" + path}${name.endsWith(".wasm") ? "?module" : ""}"`;
    })]));
}
