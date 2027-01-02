import type { IncomingMessage, ServerResponse } from "node:http";
import type * as Here from "./index.mjs";
import type { Job, Made } from "./serve.mjs";

export { KotsubuError, MAX_INPUT_BYTES, accepted } from "./index.mjs";
export type * from "./index.mjs";
/**
 * The same functions as in "kotsubu", but they work in threads: the thread that calls them stays free.
 * There are up to four of these, and each of them takes about 14 MB. They start when somebody needs them, and end after ten seconds without work.
 */
export const convert: typeof Here.convert, optimize: typeof Here.optimize, metadata: typeof Here.metadata, placeholder: typeof Here.placeholder, warmUp: typeof Here.warmUp;
/** `heavy` for serve(): threads, so that other requests go on. By default, there is one less than the computer has CPUs. Also for Bun and Deno. */
export function threads(count?: number): (job: Job) => Promise<Made>;
/** For http.createServer(): answers as a function from a Request to a Response does. It only passes on requests without a body. */
export function listener(handler: (request: Request) => Response | Promise<Response>): (incoming: IncomingMessage, outgoing: ServerResponse) => Promise<void>;
