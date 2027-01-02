import { readFile } from "node:fs/promises";
import { KotsubuError } from "../errors.mjs";
import { creating, loading } from "./codec.mjs";

export const codec = loading(async name => {
    const bytes = await readFile(new URL("../wasm/" + name + ".wasm", import.meta.url));
    try {
        return await WebAssembly.compile(bytes);
    } catch (cause) {
        // Older versions don't know relaxed SIMD.
        throw process.versions.bun ? new KotsubuError("CODEC_ERROR", "Kotsubu needs Bun 1.5 or newer.", { cause }) : cause;
    }
});
export const create = creating(codec);
