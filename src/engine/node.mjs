import { readFile } from "node:fs/promises";
import { creating, loading } from "./codec.mjs";

export const codec = loading(async name => WebAssembly.compile(await readFile(new URL("../wasm/" + name + ".wasm", import.meta.url))));
export const create = creating(codec);
