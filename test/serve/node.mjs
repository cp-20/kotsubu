import { Kotsubu } from "./dist/node.mjs";
import { listen, node } from "./dist/nodejs.mjs";
import { app } from "./app.mjs";

const fetch = app({ ORIGIN: process.env.ORIGIN, Kotsubu, provider: node() });
if (globalThis.Bun) { const { port } = Bun.serve({ port: 0, hostname: "127.0.0.1", fetch }); console.log(`port ${port}`); }
else if (globalThis.Deno) Deno.serve({ port: 0, hostname: "127.0.0.1", onListen: ({ port }) => console.log(`port ${port}`) }, fetch);
else { const server = listen(0, fetch); server.on("listening", () => console.log(`port ${server.address().port}`)); }
