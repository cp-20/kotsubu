// One of the threads of ../nodejs.mjs
import { parentPort } from "node:worker_threads";
import { convert } from "../node.mjs";

parentPort.on("message", async ({ body, options }) => {
    try {
        const { data, contentType } = await convert(body, options);
        // Its memory may be larger than the file, and then others could use it.
        const own = data.byteLength === data.buffer.byteLength ? data : data.slice();
        parentPort.postMessage({ data: own, contentType }, [own.buffer]);
    } catch (error) {
        parentPort.postMessage({ code: error.code ?? "CODEC_ERROR", message: error.message });
    }
});
