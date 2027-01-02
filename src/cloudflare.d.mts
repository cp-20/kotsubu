import { DurableObject, WorkerEntrypoint } from "cloudflare:workers";
import type { Provider } from "./index.mjs";

/** For `new Kotsubu(cloudflare())`. `keep`: results stay when the cache has forgotten them, so nobody waits for the same picture again. */
export function cloudflare(options?: { keep?: boolean }): Provider;
/** Makes the pictures. Export it from the main module of the Worker, and name it in "new_sqlite_classes" of its migrations. */
export class Images extends DurableObject {}
/**
 * Data centers near each other share their results if the main module also exports this class, and if Workers Cache is on for it:
 * `"exports": { "Pictures": { "type": "worker", "cache": { "enabled": true } } }`. Your own code still runs for each request.
 */
export class Pictures extends WorkerEntrypoint {
    fetch(request: Request): Promise<Response>;
}
