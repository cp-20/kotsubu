import { DurableObject } from "cloudflare:workers";
import type { Job, Made, Results } from "./serve.mjs";

/** Export this class from the main module of the Worker, and name it in "new_sqlite_classes" of its migrations. */
export class Images extends DurableObject {
    convert(key: string, body: Job["body"], options: Job["options"], size?: number, improve?: boolean): Promise<Omit<Made, "improve"> & { improve?: boolean } | { code: string; message: string }>;
    /** A smaller file for the same key, or nothing. It only comes when no visitor waits for this object. */
    improve(key: string): Promise<Made | undefined>;
}
/**
 * For serve(): every picture becomes a new file in a Durable Object, which has 30 s of CPU time for it, and the results stay in the cache of the data center.
 * `each` is the number of objects for one data center, by default 4. `objects` is a binding for the class, if it has another name or is in another Worker.
 */
export function cloudflare(options?: { objects?: DurableObjectNamespace<Images>; each?: number }): { heavy(job: Job): Promise<Made>; cache: Results; after(work: Promise<unknown>): void };
/** A file of R2 as a Response: `source: async () => fromR2(await env.BUCKET.get(name))` */
export function fromR2(object: R2ObjectBody | null): Response | null;
