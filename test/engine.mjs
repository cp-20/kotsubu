// The common module of dist/ with all of its parts, as kotsubu/lite has it. Tests that count its instances, or change one, make them here.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { joined } from "../dist/engine/links.mjs";
import { codec } from "../dist/engine/node.mjs";
import { stepsOf } from "../dist/engine/steps.mjs";
import all from "../dist/parts/node/all.mjs";
import lite from "../dist/parts/node/lite.mjs";

/** For createAPI(): what becomes a picture while it comes */
export const early = { steps: stepsOf(all) };
export const names = ["core", ...lite.map(({ file }) => file)];
export const read = name => readFileSync(new URL(`../dist/wasm/${name}.wasm`, import.meta.url));
const [first, ...parts] = names.map(name => new WebAssembly.Module(read(name)));

/** The parts expect a memory as large as that of the common module at the beginning. These ones also take a smaller one. */
const modest = names.slice(1).map(name => {
    const file = read(name), memory = file.indexOf("memory", 0, "latin1"), pages = memory + 8; // After its kind and the flags
    assert.deepEqual([...file.subarray(memory + 6, pages)], [2, 1], name + " imports a memory with a limit");
    assert(file[pages] < 128, "The number of pages has a single byte");
    file[pages] = 1;
    return new WebAssembly.Module(file);
});
/** A function that makes an instance, without waiting for anything. `core` can be another version of the common module, also with less memory. */
export const factory = core => joined(core ?? first, core ? modest : parts);
/** The same as in Node.js, where the first calls wait. `make` gets the function that makes an instance. */
export const core = (make = create => create()) => codec(names, (core, ...parts) => make(joined(core, parts)));
