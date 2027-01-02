import type { IncomingMessage, ServerResponse } from "node:http";
import type * as Here from "./index.mjs";
import type { Job, Made, ServeOptions, Store } from "./serve.mjs";

export { KotsubuError, MAX_INPUT_BYTES, accepted } from "./index.mjs";
export type * from "./index.mjs";
/**
 * The same functions as in "kotsubu", but they work in threads: the thread that calls them stays free.
 * There are up to four of these, and each of them takes about 14 MB. They start when somebody needs them, and end after ten seconds without work.
 */
export const convert: typeof Here.convert, optimize: typeof Here.optimize, metadata: typeof Here.metadata, placeholder: typeof Here.placeholder, warmUp: typeof Here.warmUp;
/** `heavy` for serve(): threads, so that other requests go on. By default, there is one less than the computer has CPUs. Also for Bun and Deno. */
export function threads(count?: number): (job: Job) => Promise<Made>;
/**
 * `store` for serve(): a folder whose files stay when the process ends. Several processes can share it. With more than `bytes` altogether, by default 1 GiB, those go that
 * nobody has asked for the longest. Other files in this folder are never touched.
 */
export function folder(path: string, options?: { bytes?: number }): Store;
/**
 * A whole website with smaller pictures at the same addresses. `site` answers as the website does without them. Everything that isn't a JPEG, PNG, GIF, BMP, TIFF or HEIC
 * file stays as it is. `width` and `height` are the most pixels that a picture may have, by default 2048.
 */
export function website(site: (request: Request) => Response | Promise<Response>, options?: Pick<Here.ConvertOptions, "quality" | "effort" | "colors" | "width" | "height"> & Pick<ServeOptions, "heavy" | "cache" | "store" | "onError"> & { patience?: number | "auto" }): (request: Request) => Promise<Response>;
/** For http.createServer(): answers as a function from a Request to a Response does. It only passes on requests without a body. */
export function listener(handler: (request: Request) => Response | Promise<Response>): (incoming: IncomingMessage, outgoing: ServerResponse) => Promise<void>;
