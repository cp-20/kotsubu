// Types of kotsubu, for those who bring it to another place
/** What Kotsubu needs from a place. Only `run` has to be there. */
export interface Provider {
    /** Does the work, here or somewhere else. run() of a Kotsubu without a provider does it here. */
    run(job: Job): Promise<Result>;
    /** Results for the next visitors. Without it, they stay in the memory of this process. */
    readonly cache?: Results;
    /** Results that stay longer. They only come here when nothing smaller follows soon. Without `later`, every answer waits for this. */
    readonly keep?: Results | undefined;
    /** Work that goes on after the answer. Without it, the answer waits for all of it, and nobody looks for a smaller file. */
    later?(work: Promise<unknown>): void;
    /** What your own website has at this address, for fetch() without `origin` and `source` */
    site?(request: Request): Promise<Response>;
}
export interface Job {
    /** "clean" takes out what a camera has written, and changes nothing else. Without an answer for it, Kotsubu does it here. */
    task: "convert" | "optimize" | "metadata" | "placeholder" | "clean";
    /** They can become JSON on their way. */
    options: object;
    /** Which formats the one who asks has. Somebody else who runs the same program can find them by this name. */
    formats: string;
    /** The original. Whoever calls this again gets it again. It fails if there is none. */
    open(): Promise<Original>;
    /** Somebody waits. Otherwise, the smallest file counts. Then null says that none is smaller, and no answer that there was no time. */
    hurry: boolean;
    /** The same for the same work */
    key: string;
    /** Of the visitor, for a place nearby. There is none if somebody calls convert(). */
    request?: Request;
}
export interface Original {
    body: ReadableStream<Uint8Array> | Uint8Array<ArrayBuffer>;
    /** In bytes, or 0 if nobody knows it */
    size: number;
    /** Its Content-Type */
    type?: string;
    /** Nobody keeps the result, so the same job never comes without `hurry`. */
    once?: boolean;
}
/**
 * What run() gives: for a picture, at least `data` and `contentType`, and for the other tasks what the function with this name gives. `rough`: with more time, it gets smaller. Then the same
 * job comes once more without `hurry`. `tag` is for the header ETag, if somebody has one already. For "clean", `data` can be a stream.
 */
export type Result = { data: Uint8Array<ArrayBuffer>; contentType: string; rough?: boolean; tag?: string } | object | null | undefined;
/** What set() got has to come back from get() as it was, with all headers. It may forget everything at any time. */
export interface Results {
    get(key: string, request: Request): Promise<Response | undefined>;
    set(key: string, result: Response, request: Request): Promise<unknown>;
    delete(key: string, request: Request): Promise<unknown>;
}
