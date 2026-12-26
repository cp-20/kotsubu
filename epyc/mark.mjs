// node mark.mjs FILE.wasm LABEL: append a section that means nothing. V8 shares the compiled code of modules with the same bytes,
// so two identical packages in one process are faster than others. Mark every package of a comparison, each with a label of its own.
import { appendFileSync, readFileSync } from "node:fs";
const [file, label] = process.argv.slice(2);
if (!file || !/^[\w.-]{1,60}$/.test(label ?? "")) throw new Error("node mark.mjs FILE.wasm LABEL");
if (!readFileSync(file).subarray(0, 4).equals(Buffer.from("\0asm"))) throw new Error(file + " isn't a WebAssembly module");
const name = Buffer.from("kotsubu-" + label);
appendFileSync(file, Buffer.concat([Buffer.from([0, name.length + 1, name.length]), name]));
