// The common module of dist/ with all of its parts, as kotsubu/lite has it. Tests that count its instances, or change one, make them here.
import { readFileSync } from "node:fs";
import { joined } from "../dist/engine/links.mjs";
import { codec } from "../dist/engine/node.mjs";
import lite from "../dist/parts/node/lite.mjs";

export const names = ["core", ...lite.map(({ file }) => file)];
export const read = name => readFileSync(new URL(`../dist/wasm/${name}.wasm`, import.meta.url));
const [first, ...parts] = names.map(name => new WebAssembly.Module(read(name)));

/** A function that makes an instance, without waiting for anything. `core` can be another version of the common module. */
export const factory = (core = first) => joined(core, parts);
/** The same as in Node.js, where the first calls wait. `make` gets the function that makes an instance. */
export const core = (make = create => create()) => codec(names, (core, ...parts) => make(joined(core, parts)));
