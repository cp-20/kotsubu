import type { Server } from "node:http";
import type { Provider } from "./index.mjs";

/** For `new Kotsubu(node())` in Node.js, Bun and Deno: threads do the work, so other requests go on. `keep`: results stay in this folder, also after a restart. */
export function node(options?: { keep?: string }): Provider;
/** A server that answers with what the function gives. It only passes on requests without what somebody sends in them. */
export function listen(port: number, answer: (request: Request) => Response | Promise<Response>): Server;
