import type { Accept, ConvertOptions, OutputFormat } from "./index.mjs";

/** What a picture needs to become a new file somewhere else. It can be sent: to a thread, another Worker or another computer. */
export interface Job {
    /** The same for the same work, so that somebody else can recognize it. */
    key: string;
    /** The source, which nobody has read yet if it's a stream. */
    body: ReadableStream<Uint8Array> | Uint8Array<ArrayBuffer>;
    /** The bytes of the source, if it says its Content-Length, or else 0. Above 8 MiB, one can need most of 128 MB of memory. */
    size: number;
    /** What the source says it is, such as "image/gif" */
    type?: string;
    /**
     * For convert(), of any entry: nobody knows here which formats yours can write, so `format` and `accept` have no type. They are an OutputFormat and a list
     * of "avif", "webp", "jpeg" and "png", and one of them is always there.
     */
    options: Omit<ConvertOptions, "format"> & { format?: any; accept?: any };
    /** What the visitor has sent, for example to choose a place nearby. */
    request: Request;
    /** Whether the result goes to a cache, where a smaller one could take its place: then the answer can have `improve`. */
    improve: boolean;
    /** Nobody waits for this one. So it should be as small as possible, and nobody else should wait for it. Without time for that, the answer is nothing. */
    late?: boolean;
    /** The source once more, for somebody who wants to ask two others at the same time. Nothing if it's gone. This function is the only part that can't be sent. */
    again(): Promise<ReadableStream<Uint8Array> | Uint8Array<ArrayBuffer> | undefined>;
}
export interface Made {
    data: Uint8Array<ArrayBuffer>;
    contentType: string;
    /** For the header ETag. Without it, this is a hash of the data. */
    tag?: string;
    /** A smaller file, or nothing. serve() calls this when the visitor has the first one and the cache too, and nobody waits for it. */
    improve?(): Promise<Made | null | undefined>;
    /** All others get this file, too, until improve() has ended. Then the cache only gets one file, the better one. */
    held?: boolean;
    /** There was no time or no room to look for a smaller file. After ten minutes, serve() gives the next visitor this one, and asks again for a smaller one, with `late`. */
    unfinished?: boolean;
}
/** Where the results stay. A Cache of the standard API fits, and so does a small object of your own. */
export interface Results {
    match(key: string): Response | undefined | Promise<Response | undefined>;
    /** The header Cache-Control says how long the result may stay. A smaller file can come for the same key later. Some responses are only notes, without a body. Without `after`, the answer waits for this. */
    put(key: string, response: Response): unknown;
    /**
     * The last file for this key, for caches somewhere else that can't get a better one later. If a smaller one is still possible, the header X-Kotsubu-Again begins with
     * the time in milliseconds from which somebody looks for it.
     */
    share?(key: string, response: Response): unknown;
    /** A result from somewhere else, if match() has nothing. If that takes more than 0.04 s, the picture is also made, and whoever is first has won. */
    nearby?(key: string): Promise<Response | undefined>;
    /** For a picture that is gone. Without this, it stays as long as its header says. */
    delete?(key: string): unknown;
}
/**
 * Files that stay when their time is over, and when the cache has lost them. Then nobody has to make the same picture again. Each has a header Cache-Control, but the
 * store doesn't have to look at it: it gives back what it has. It may forget files at any time. `request` is that of the visitor, for a place nearby.
 */
export interface Store {
    match(key: string, request: Request): Promise<Response | undefined>;
    put(key: string, response: Response, request: Request): Promise<unknown>;
    delete(key: string, request: Request): Promise<unknown>;
}
/** A picture that a visitor gets without a conversion */
export interface Original {
    body: ReadableStream<Uint8Array>;
    /** The bytes of it, or 0 if nobody knows */
    size: number;
    request: Request;
    /** The same once more. Nothing if it's gone. */
    again(): Promise<ReadableStream<Uint8Array> | undefined>;
}
export interface ServeOptions {
    /** convert() of kotsubu or of any smaller entry. Without `heavy`, it makes all pictures whose files have up to 8 MiB. */
    convert?(input: ReadableStream<Uint8Array> | Uint8Array<ArrayBuffer>, options: any): Promise<Made>;
    /** Makes the pictures that would take too long here, or all of them without `convert`. An error should have the `code` of a KotsubuError. */
    heavy?(job: Job): Promise<Made | undefined>;
    /**
     * If a visitor gets a picture as it is, it doesn't have what the camera has written, such as the place. With `false`, everything stays in. `cloudflare()` has a function
     * here, which lets an object do this work. Without a result, the answer is 415.
     */
    strip?: boolean | ((original: Original) => ReadableStream<Uint8Array> | undefined | Promise<ReadableStream<Uint8Array> | undefined>);
    cache?: Results;
    /** Behind the cache: files that stay. Without this, somebody has to make a picture again when its time is over. */
    store?: Store;
    /** Sources with more bytes stay as they are, and onError doesn't hear about it. By default, and at most, that's 32 MiB with `heavy`, 256 MiB for most JPEG files with cloudflare() and threads(), and else 8 MiB, and onError does. */
    maxBytes?: number;
    /** Gets the work that goes on after the answer, such as waitUntil() of a Worker. It never fails. Where a process just goes on, nobody needs this. */
    after?(work: Promise<unknown>): void;
    /** Why a visitor gets a picture as it was. By default, this goes to console.error(). */
    onError?(error: unknown, request: Request): void;
}
export interface PictureOptions extends Omit<ConvertOptions, "format" | "dpr"> {
    /** An address, or a function that gives the file. It can run twice. Never take an address from a visitor without a check. */
    source: string | URL | (() => Response | null | undefined | Promise<Response | null | undefined>);
    /** What names the source for the cache. By default, this is its address, or that of the request if the source is a function. */
    key?: string;
    /** Without it, the formats of the header Accept count. */
    format?: OutputFormat;
    accept?: Accept;
    /** The widths that visitors can choose with ?w=…: they get the next larger one. With fit "cover", the height follows, so the shape stays. */
    widths?: readonly number[];
    /** Pixels of the screen for each one of the page: a number, or "auto" for ?dpr=… and the header Sec-CH-DPR, which become 1, 2 or 3. */
    dpr?: number | "auto";
    /**
     * How many milliseconds a visitor waits for `heavy`. After that, this one gets the picture as it is, without what the camera has written, and the smaller one
     * goes to the cache when it's ready. By default, visitors always wait. "auto": as long as the original takes at 10 Mbit/s, but 1 to 8 s, and always for
     * `fit: "cover"` and `frame`, where the original is another picture.
     */
    patience?: number | "auto";
    /** The header of the answer. By default, this is that of the source, or a day. */
    cacheControl?: string;
}

/** A server for pictures that doesn't belong to one platform: it makes a Response from a Request. */
export function serve(options: ServeOptions): (request: Request, options: PictureOptions) => Promise<Response>;
/** The newest results, in the memory of this process. */
export function memory(bytes?: number): Results;
