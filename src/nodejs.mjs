// The entry point for Node.js, Bun and Deno
import { createServer } from "node:http";
import { Readable } from "node:stream";
import { pipeline } from "node:stream/promises";

export { node } from "./providers/node/provider.mjs";

/** A server that answers with what `answer` gives for a Request. It doesn't pass on what somebody sends. */
export const listen = (port, answer) => createServer(async (incoming, outgoing) => {
    try {
        const headers = Object.entries(incoming.headers).flatMap(([name, value]) => [value].flat().map(one => [name, one])).filter(([name]) => !name.startsWith(":"));
        const response = await answer(new Request(new URL(incoming.url, `http://${incoming.headers.host ?? "localhost"}`), { method: incoming.method, headers }));
        outgoing.writeHead(response.status, Object.fromEntries(response.headers));
        if (response.body) await pipeline(Readable.fromWeb(response.body), outgoing); else outgoing.end();
    } catch (error) {
        // Somebody who goes before the picture is there is no problem.
        if (error?.code !== "ERR_STREAM_PREMATURE_CLOSE") console.error(error);
        if (!outgoing.headersSent) outgoing.writeHead(500);
        outgoing.end();
    }
}).listen(port);
