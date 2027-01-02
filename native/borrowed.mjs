// borrowed.mjs: what a part of the package may take from another one, and why an app can do without that one.
//
// An app has only the parts that it imports. So a part may only call core.wasm and itself, or a file that seems fine in the full package can't be read or
// written there. Until 0.13.0, the reader for WebP took the tables of lossless files from the writer for WebP, and apps without
// that one refused such files. parts.mjs stops if anything isn't in this list, and test/custom.test.mjs looks at the modules of the package again.
import { strict as assert } from "node:assert";

/** Each entry: the part that calls, the one that is called, the functions, and the reason */
export const borrowed = [
    ["read-gif", "write-webp", /^movie_/, "These write animated WebP and PNG files. For the latter, write/webp is in the documentation."],
    ["read-tiff", "read-jpeg", /^jpeg_/, "For a TIFF file with JPEG data inside. That is in the documentation."],
    ["read-tiff", "read-webp", /^webp_(start|rows|finish)$/, "For a TIFF file with WebP data inside. That is in the documentation."],
    ["write-webp", "write-png", /^png_movie_/, "These write an animated PNG file, and only get a call if the output is PNG."],
    ["write-jpeg", "read-jpeg", /^jpeg_(reader|layers)_/, "These repack a JPEG file. An app that reads none never does that."],
];

const functions = list => list.filter(({ kind }) => kind === "function").map(({ name }) => name);

/** Check modules by their names: every function that one imports has to be in the core, or in the list above. */
export function checkBorrowed(modules) {
    const offers = new Map(Object.entries(modules).map(([name, module]) => [name, new Set(functions(WebAssembly.Module.exports(module)))])), used = new Set(), wrong = [];
    for (const [part, module] of Object.entries(modules)) for (const name of part === "core" ? [] : functions(WebAssembly.Module.imports(module))) {
        if (offers.get("core").has(name)) continue;
        for (const [other, own] of offers) if (other !== part && own.has(name)) {
            const entry = borrowed.find(([to, from, names]) => to === part && from === other && names.test(name));
            entry ? used.add(entry) : wrong.push(`${part} takes ${name}() from ${other}`);
        }
    }
    assert.deepEqual(wrong, [], "An app can have the first part without the second one. Add the file with this function to the first part, or to the core, in native/parts.mjs");
    assert.deepEqual(borrowed.filter(entry => !used.has(entry)).map(([to, from]) => `${to} from ${from}`), [], "No part needs these exceptions of native/borrowed.mjs any more");
}
