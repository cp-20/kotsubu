import { DurableObject, WorkerEntrypoint } from "cloudflare:workers";
import type { ConvertOptions } from "./index.mjs";
import type { Job, Made, Original, Results, Store } from "./serve.mjs";

/** Export this class from the main module of the Worker, and name it in "new_sqlite_classes" of its migrations. */
export class Images extends DurableObject {
    convert(key: string, body: Job["body"], options: Job["options"], size?: number, improve?: boolean): Promise<Omit<Made, "improve"> & { improve?: boolean } | { code: string; message: string }>;
    /** A smaller file for the same key, or nothing. It only comes when no visitor waits for this object. */
    improve(key: string): Promise<Made | null | undefined>;
    /** For the option `store` */
    read(name: string): Promise<{ data: ArrayBuffer; headers: Record<string, string> } | undefined>;
    write(name: string, data: Uint8Array, headers: Record<string, string>, limits: { bytes: number; rows: number }): Promise<boolean>;
    erase(name: string): Promise<void>;
    renew(body: Job["body"], options: Job["options"], size?: number): Promise<Omit<Made, "improve"> | { code: string; message: string } | undefined>;
    /** The picture in the body of the request without what the camera has written, or 415 if that isn't possible */
    fetch(request: Request): Promise<Response>;
    /** Keeps a result for some seconds, until Workers Cache has asked for it. */
    keep(id: string, data: Uint8Array, headers: Record<string, string>): void;
    kept(id: string): { data: Uint8Array<ArrayBuffer>; headers: Record<string, string> } | undefined;
}
/**
 * Data centers near each other share their results if the main module also exports this class, and if Workers Cache is on for it:
 * `"exports": { "Pictures": { "type": "worker", "cache": { "enabled": true } } }`. Your own code still runs for each request.
 */
export class Pictures extends WorkerEntrypoint {
    fetch(request: Request): Promise<Response>;
}
export interface ObjectOptions {
    /** A binding for the class, if it has another name or is in another Worker */
    objects?: DurableObjectNamespace<Images>;
    /** The number of objects for one data center, by default 4 */
    each?: number;
    /** The number of other objects for large animations, by default 16, or 0 with `each`. With 0, they take those of all other pictures, which wait for them then. */
    animations?: number;
    /**
     * Keeps results in the storage of an object, one for each data center, so that nobody has to make the same picture again. `bytes` is what it may have, by default 256 MiB,
     * and `rows` how many rows it may write in a day, by default 2000. Each new file needs two. With more, the others just don't stay.
     */
    store?: boolean | { bytes?: number; rows?: number };
}
/** For serve(): every picture becomes a new file in a Durable Object, which has 30 s of CPU time for it, and the results stay in the cache of the data center. */
export function cloudflare(options?: ObjectOptions): { heavy(job: Job): Promise<Made>; strip(original: Original): Promise<ReadableStream<Uint8Array> | undefined>; cache: Results; store?: Store; after(work: Promise<unknown>): void };
/**
 * An object with the methods of the binding for Cloudflare Images, for code that was written for it: `{ ...env, IMAGES: imagesBinding({ request }) }`. It makes pictures
 * in a Durable Object, or in this Worker if there is none. Whatever it can't do is an error with the same `code` as in Cloudflare's, such as draw(), text(), hosted, blur
 * or rotate. Pictures never grow. Without `quality`, each one gets what it needs. With `request`, all visitors of a data center share its objects. Nothing stays in a cache.
 */
export function imagesBinding(options?: ObjectOptions & { request?: Request }): ImagesBinding;
export interface WebsiteOptions extends ObjectOptions, Pick<ConvertOptions, "quality" | "effort" | "colors"> {
    /** No picture gets more pixels than that in one direction. By default, both are 2048. */
    width?: number;
    height?: number;
    /** How many milliseconds a visitor waits before the original comes, or "auto", as for kotsubu/serve, which is the default here */
    patience?: number | "auto";
    /** Why a picture stays as it is. By default, this goes to console.error(). */
    onError?(error: unknown, request: Request): void;
}
/**
 * A whole website with smaller pictures at the same addresses: `export default website()`. `site` is a Worker with a website. Without it, that is what this Worker has as
 * static files (the binding ASSETS), or else the server behind its address. Everything that isn't a JPEG, PNG, GIF, BMP, TIFF or HEIC file stays as it is.
 */
export function website<Site extends { fetch?: unknown } = {}>(site?: Site, options?: WebsiteOptions): Site & { fetch(request: Request, env?: any, context?: any): Promise<Response> };
/** A file of R2 as a Response: `source: async () => fromR2(await env.BUCKET.get(name))` */
export function fromR2(object: R2ObjectBody | null): Response | null;
