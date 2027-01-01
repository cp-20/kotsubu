import type { IncomingMessage, ServerResponse } from "node:http";
import type { Job, Made } from "./serve.mjs";

/** `heavy` for serve(): threads, so that other requests go on. By default, there is one less than the computer has CPUs. Also for Bun and Deno. */
export function threads(count?: number): (job: Job) => Promise<Made>;
/** For http.createServer(): answers as a function from a Request to a Response does. It only passes on requests without a body. */
export function listener(handler: (request: Request) => Response | Promise<Response>): (incoming: IncomingMessage, outgoing: ServerResponse) => Promise<void>;
