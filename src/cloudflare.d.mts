import { DurableObject } from "cloudflare:workers";
import type { Job, Made, Original, Results } from "./serve.mjs";

/** Export this class from the main module of the Worker, and name it in "new_sqlite_classes" of its migrations. */
export class Images extends DurableObject {
    convert(key: string, body: Job["body"], options: Job["options"], size?: number, improve?: boolean): Promise<Omit<Made, "improve"> & { improve?: boolean } | { code: string; message: string }>;
    /** A smaller file for the same key, or nothing. It only comes when no visitor waits for this object. */
    improve(key: string): Promise<Made | undefined>;
    /** The picture in the body of the request without what the camera has written, or 415 if that isn't possible */
    fetch(request: Request): Promise<Response>;
}
export interface ObjectOptions {
    /** A binding for the class, if it has another name or is in another Worker */
    objects?: DurableObjectNamespace<Images>;
    /** The number of objects for one data center, by default 4 */
    each?: number;
}
/** For serve(): every picture becomes a new file in a Durable Object, which has 30 s of CPU time for it, and the results stay in the cache of the data center. */
export function cloudflare(options?: ObjectOptions): { heavy(job: Job): Promise<Made>; strip(original: Original): Promise<ReadableStream<Uint8Array> | undefined>; cache: Results; after(work: Promise<unknown>): void };
/**
 * An object with the methods of the binding for Cloudflare Images, for code that was written for it: `{ ...env, IMAGES: imagesBinding({ request }) }`. It makes pictures
 * in a Durable Object, or in this Worker if there is none. Whatever it can't do is an error with the same `code` as in Cloudflare's, such as draw(), text(), hosted, blur
 * or rotate. Pictures never grow. Without `quality`, each one gets what it needs. With `request`, all visitors of a data center share its objects. Nothing stays in a cache.
 */
export function imagesBinding(options?: ObjectOptions & { request?: Request }): ImagesBinding;
/** A file of R2 as a Response: `source: async () => fromR2(await env.BUCKET.get(name))` */
export function fromR2(object: R2ObjectBody | null): Response | null;
