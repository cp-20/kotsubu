import { createServer } from "node:http";
import { convert } from "./dist/node.mjs";
import { listener, threads } from "./dist/nodejs.mjs";
import { memory } from "./dist/serve.mjs";
import { app } from "./app.mjs";

const handler = app({ ORIGIN: process.env.ORIGIN, convert, heavy: threads(2), cache: memory() });
if (globalThis.Bun) { const { port } = Bun.serve({ port: 0, hostname: "127.0.0.1", fetch: handler }); console.log(`port ${port}`); }
else if (globalThis.Deno) Deno.serve({ port: 0, hostname: "127.0.0.1", onListen: ({ port }) => console.log(`port ${port}`) }, handler);
else { const server = createServer(listener(handler)).listen(0, "127.0.0.1", () => console.log(`port ${server.address().port}`)); }
