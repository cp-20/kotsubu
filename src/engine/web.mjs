// What runs in a thread of a browser, or in the page if it can't have threads
import all from "../parts/node/all.mjs";
import { creating, loading } from "./codec.mjs";
import { opening, stepsOf } from "./steps.mjs";
import { knows, withoutRelaxed } from "./relaxed.mjs";
import { works } from "./works.mjs";

// All names are written out, because bundlers look for exactly this.
const files = {
    core: new URL("../wasm/core.wasm", import.meta.url), heic: new URL("../wasm/heic.wasm", import.meta.url),
    "avif-read": new URL("../wasm/avif-read.wasm", import.meta.url), "avif-write": new URL("../wasm/avif-write.wasm", import.meta.url),
    "read-gif": new URL("../wasm/read-gif.wasm", import.meta.url), "read-jpeg": new URL("../wasm/read-jpeg.wasm", import.meta.url),
    "read-png": new URL("../wasm/read-png.wasm", import.meta.url), "read-svg": new URL("../wasm/read-svg.wasm", import.meta.url),
    "read-tiff": new URL("../wasm/read-tiff.wasm", import.meta.url), "read-webp": new URL("../wasm/read-webp.wasm", import.meta.url),
    "write-jpeg": new URL("../wasm/write-jpeg.wasm", import.meta.url), "write-png": new URL("../wasm/write-png.wasm", import.meta.url),
    "write-webp": new URL("../wasm/write-webp.wasm", import.meta.url),
};
const codec = loading(async name => {
    const answer = await fetch(files[name]);
    if (!answer.ok) throw new Error(`${answer.status} ${answer.url}`);
    if (!knows()) return WebAssembly.compile(await withoutRelaxed(new Uint8Array(await answer.arrayBuffer())));
    // Only with this type, a browser compiles what has arrived while the rest is on its way.
    return answer.headers.get("content-type")?.startsWith("application/wasm") ? WebAssembly.compileStreaming(answer) : WebAssembly.compile(await answer.arrayBuffer());
});

/** The function that takes what comes, see works.mjs. `alone` means that nobody can help. */
export const take = (send, alone) => works(send, codec("heic"), share => creating(codec)(all, alone ? undefined : share), opening(stepsOf(all)));
