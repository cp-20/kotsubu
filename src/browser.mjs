// For web pages. Everything happens in threads, so the page never stops.
import { opening, stepsOf } from "./engine/steps.mjs";
import { functions } from "./providers/threads/team.mjs";
import gif from "./parts/node/read-gif.mjs";
import jpeg from "./parts/node/read-jpeg.mjs";

export { accepted } from "./engine/accept.mjs";
export { KotsubuError, MAX_INPUT_BYTES } from "./errors.mjs";

// Bundlers look for `new Worker(new URL())` and `new URL()` as they are here, and give these files other names. On its own, `import.meta.url` could be a place on the
// computer that built the page.
const core = new URL("./wasm/core.wasm", import.meta.url).href, end = "wasm/core.wasm";
function open() {
    // A page can't start a thread from another address, such as that of a CDN. But a thread of its own can import it.
    if (!core.endsWith("/" + end) || new URL(core).origin === location.origin) return new Worker(new URL("./providers/browser/web-thread.mjs", import.meta.url), { type: "module" });
    const file = URL.createObjectURL(new Blob([`import ${JSON.stringify(core.slice(0, -end.length) + "providers/browser/web-thread.mjs")};`], { type: "text/javascript" })), options = { type: "module" };
    return new Worker(file, options);
}

// Large sources go to a thread while they come, and a JPEG file can have more than 32 MiB then.
const comes = opening(stepsOf([gif, jpeg]));

// Some pages can't have threads, for example because of their Content-Security-Policy. Then they do it themselves.
let alone;
function start({ message, gone }) {
    const waiting = [];
    let worker, send;
    async function stay() {
        worker = undefined;
        const { take } = await import("./providers/browser/web.mjs");
        // Without a network, this fails, too, and the next thread may start.
        alone = true;
        begin(take(message));
    }
    function begin(how) {
        send = how;
        for (const all of waiting.splice(0)) send(...all);
    }
    try {
        if (alone) throw alone;
        worker = open();
        worker.onerror = error => send ? gone(error) : stay().catch(gone);
        worker.onmessage = ({ data }) => data.ready ? begin((...all) => worker.postMessage(...all)) : message(data);
    } catch {
        stay().catch(gone);
    }
    return { send: (...all) => send ? send(...all) : waiting.push(all), hold() {}, end: () => worker?.terminate() };
}

// Nobody can ask how much memory there is, and it's the computer of a visitor.
const most = () => Math.max(1, Math.min(4, (navigator.hardwareConcurrency || 2) - 1));
export const { convert, optimize, metadata, placeholder, warmUp } = functions(start, most, 30_000, comes);
