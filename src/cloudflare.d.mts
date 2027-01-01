import { DurableObject } from "cloudflare:workers";
import type { Job, Made, Results } from "./serve.mjs";

/** Export this class from the main module of the Worker, and name it in "new_sqlite_classes" of its migrations. */
export class Images extends DurableObject {
    convert(key: string, body: Job["body"], options: Job["options"]): Promise<Made | { code: string; message: string }>;
}
/**
 * For serve(): every picture becomes a new file in a Durable Object, which has 30 s of CPU time for it, and the results stay in the cache of the data center.
 * `each` is the number of objects for one data center, by default 4. `objects` is a binding for the class, if it has another name or is in another Worker.
 */
export function cloudflare(options?: { objects?: DurableObjectNamespace<Images>; each?: number }): { heavy(job: Job): Promise<Made>; cache: Results };
/** A file of R2 as a Response: `source: async () => fromR2(await env.BUCKET.get(name))` */
export function fromR2(object: R2ObjectBody | null): Response | null;
