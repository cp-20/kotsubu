import type { ImageFormat, OutputFormat } from "./parts/formats.mjs";
import type { Job, Provider, Result } from "./serve/provider.mjs";

export type { Job, Original, Provider, Result, Results } from "./serve/provider.mjs";
/** Keep the input unchanged until the promise settles. Streams must be unlocked and bytes must not be shared memory. */
export type ImageInput = Uint8Array | ArrayBuffer | ReadableStream<Uint8Array> | Blob;

export type { ImageFormat, OutputFormat };
export type ContentType<F extends ImageFormat> = F extends "svg" ? "image/svg+xml" : `image/${F}`;
export interface ResizeOptions {
    /** Fit inside this width. Raster images never grow. Integer from 1 to 8192. */
    width?: number;
    /** Fit inside this height. Raster images never grow. Integer from 1 to 8192. */
    height?: number;
    /**
     * How many pixels of the screen are in the width of one CSS pixel, from 1 to 4. Width and height are CSS pixels then, so { width: 360, dpr: 2 } gives up to
     * 720 pixels. With quality "auto", the picture only has to look good at the size in which it is shown, which takes far fewer bytes. Default 1.
     */
    dpr?: number;
    /**
     * "inside" is the default: all of the picture is there, and one side can be shorter than its bound. "cover" needs both bounds, and cuts off what is too much,
     * so that the picture has their shape. It still never grows: a source with fewer pixels only gets the shape.
     */
    fit?: "inside" | "cover";
    /**
     * Which part stays with fit "cover": numbers from 0 to 1, as in object-position of CSS. { x: 0.3, y: 0.5 } puts the point at 30 % of the width of the picture at
     * 30 % of the width of the result, so this point is always in it. { x: 0, y: 0 } is the corner at the top left. Default: 0.5 for both, the middle.
     */
    position?: { x?: number; y?: number };
}

/** What the format of a result can be with "auto": lossy or exact files in WebP and AVIF, or in JPEG and PNG for all others */
export type AutoFormat = "avif" | "webp" | "jpeg" | "png";
/** What somebody can show: the Accept header of a request, or a list of formats. Without one, WebP counts, but AVIF doesn't. */
export type Accept = string | null | undefined | readonly ImageFormat[];
/** The formats that can come out for a list, or all for a header. `D` is the one for a list without any of the formats `O`. */
export type AcceptedFormat<A, O extends OutputFormat = OutputFormat, D extends OutputFormat = "webp"> =
    A extends readonly (infer F)[] ? [Extract<F, O & AutoFormat>] extends [never] ? D : Extract<F, O & AutoFormat> : O & AutoFormat;

/** Let Kotsubu pick the format that is probably the smallest at the same look. With `accept`, nobody has to write the format. */
export type AutoOptions<A extends Accept = Accept> = Omit<ConvertOptions, "format"> & ({
    format: "auto";
    /** The Accept header of the request, or a list of formats. AVIF and WebP only count if a header names them, JPEG and PNG unless it refuses them. */
    accept?: A;
} | {
    format?: "auto";
    /** The Accept header of the request, or a list of formats. AVIF and WebP only count if a header names them, JPEG and PNG unless it refuses them. */
    accept: A;
});

export interface ConvertOptions<F extends OutputFormat = OutputFormat> extends ResizeOptions {
    /** Defaults to WebP, or to "auto" with the option accept. */
    format?: F;
    /**
     * Default "auto": enough for each picture, so that nearly all look good, and no more bytes than that takes. Or 1–100, where 90 keeps small details, too.
     * WebP at 100 uses lossless encoding, and below that also if it takes about as few bytes. PNG ignores quality.
     * With format "auto", the result looks about as good as a lossy WebP file with this number, whatever its format is.
     */
    quality?: number | "auto";
    /**
     * Time against bytes, for about the same look. Default "fast": a conversion should take 10 ms on Cloudflare, as on the free plan. "balanced" has as much time as it needs, so more pictures become
     * AVIF files with format "auto", more JPEG files are repacked, and some files get smaller. "small" also looks for the smallest file: 12 to 25 times as long for still AVIF
     * files, often about twice as long for animations without losses, and 6 times for some small ones. This is a wish, and never an error: the time is only estimated, and the same options always give the same file.
     */
    effort?: "fast" | "balanced" | "small";
    /**
     * Exactly the same pixels, for WebP. PNG also takes this, because it never has losses. With other formats, it's INVALID_OPTIONS. Without it, a picture becomes the smaller kind of
     * file, and has exact pixels at quality 100. With this and without a size, optimize() writes a JPEG source as a JPEG file again, or returns it.
     */
    lossless?: true;
    /**
     * For an animation: only this frame of it as a still picture, from 0 on. If there are fewer, it's the last one. 0 is the fastest, because all frames before
     * this one have to be read, too. Still pictures don't change. optimize() doesn't return an animation as it is then.
     */
    frame?: number;
}
/** What most requests will ask for. Without a format, AVIF files are slower at first. */
export interface WarmUpOptions<F extends OutputFormat = OutputFormat> {
    format?: F | "auto";
}
export interface OptimizeOptions extends Omit<ConvertOptions, "format"> {
    /** Use "svg" to consider only vector output for an SVG source. */
    format?: OutputFormat | "svg";
}
export interface Dimensions {
    width: number;
    height: number;
    frames: number;
}

interface ImageBytes<F extends ImageFormat> {
    /** A new allocation independent of the input and Wasm memory. */
    data: Uint8Array<ArrayBuffer>;
    format: F;
    contentType: ContentType<F>;
}

export interface EncodedImage<F extends OutputFormat = OutputFormat>
    extends ImageBytes<F extends "baseline-jpeg" ? "jpeg" : F>, Dimensions {
    action: "encoded";
}

export interface OriginalImage<F extends ImageFormat = ImageFormat> extends ImageBytes<F> {
    action: "original";
}

/** A JPEG source with the same pixels in fewer bytes, and without data such as the camera. It keeps its size, whatever the options say. */
export interface RepackedImage extends ImageBytes<"jpeg">, Dimensions {
    action: "repacked";
}

export interface CompactSvg extends ImageBytes<"svg"> {
    action: "svg";
}
export type OptimizedImage = EncodedImage | OriginalImage | RepackedImage | CompactSvg;

export interface ImageMetadata<F extends ImageFormat = ImageFormat> extends Dimensions {
    format: F;
    contentType: ContentType<F>;
    byteLength: number;
    originalWidth: number;
    originalHeight: number;
}

export interface PlaceholderOptions extends ResizeOptions {
    /** Show this frame of an animation instead of the first one, which is 0. */
    frame?: number;
}
export interface Placeholder {
    /** A tiny WebP file as a `data:` URL with at most 260 characters. A browser draws it blurred if it makes it larger. */
    dataURL: string;
    /** The size that convert() gives the picture with the same options */
    width: number;
    height: number;
    /** The average color, such as "#385d2c" */
    color: string;
}

export type ErrorCode =
    | "INVALID_INPUT" | "INVALID_OPTIONS" | "LIMIT_EXCEEDED" | "UNSUPPORTED_FORMAT"
    | "UNSUPPORTED_CONVERSION" | "DECODE_FAILED" | "CODEC_ERROR";
export class KotsubuError extends Error {
    readonly code: ErrorCode;
    constructor(code: ErrorCode, message: string, options?: ErrorOptions);
}
export const MAX_INPUT_BYTES: 33554432;

/**
 * The formats of an Accept header or a list, always in the same order. A cache can use them as a part of its key, because
 * browsers send many different headers. A header that nobody can read is no error.
 */
export function accepted(accept?: Accept): ImageFormat[];

/** Encode as the smallest of the accepted formats. Send `Vary: Accept` with a result that depends on the header. */
export function convert<const A extends Accept = undefined>(input: ImageInput, options: AutoOptions<A>): Promise<EncodedImage<AcceptedFormat<A>>>;
/** Encode the requested format even when it increases the file size. */
export function convert<F extends OutputFormat>(
    input: ImageInput, options: ConvertOptions<F> & { format: F }
): Promise<EncodedImage<F>>;
export function convert(
    input: ImageInput, options?: ConvertOptions<"webp">
): Promise<EncodedImage<"webp">>;
export function convert(input: ImageInput, options?: ConvertOptions): Promise<EncodedImage>;
/**
 * Pick the smallest acceptable representation. An eligible original wins ties
 * and can exceed the bounds. It also comes back if it is too large to convert.
 * With fit "cover", it only comes back if it has the right shape already.
 * An SVG that needs cleaning can grow.
 */
export function optimize(input: ImageInput, options?: OptimizeOptions | AutoOptions): Promise<OptimizedImage>;
/** Inspect source and fitted dimensions. This reads the whole file. */
export function metadata(input: ImageInput, options?: ResizeOptions): Promise<ImageMetadata>;
/**
 * What a page can show until the picture is there: a tiny blurred picture that fits into the HTML, and the average color.
 * `width` and `height` are those of the picture itself.
 */
export function placeholder(input: ImageInput, options?: PlaceholderOptions): Promise<Placeholder>;
/**
 * Convert a few pictures so that later calls find compiled code.
 * Call it once in the global scope of a Worker, where the time does not
 * count towards the CPU limit of a request: `await warmUp();`
 * It covers JPEG, PNG, WebP, GIF and SVG input with WebP output.
 * With the format "auto" or "avif", it also makes AVIF files.
 */
export function warmUp(options?: WarmUpOptions): Promise<void>;

/** A file of R2 */
interface Stored { body: ReadableStream<Uint8Array>; size: number; httpEtag: string; httpMetadata?: { contentType?: string; cacheControl?: string } }
/** null is a 404. */
type Found = Response | Stored | Blob | ArrayBuffer | Uint8Array<ArrayBuffer> | null | undefined;
/** Without `format`, each browser gets the smallest file that it shows. */
export interface FetchOptions<O extends OutputFormat = OutputFormat> extends Pick<ConvertOptions, "width" | "height" | "fit" | "position" | "quality" | "lossless" | "frame" | "effort"> {
    /** The website with the originals. The path of the request goes behind it. Without `origin` and `source`, it's your own website. */
    origin?: string;
    /**
     * One original: its address, or a function that gives it. If the cache has the result, this function doesn't run, except for a request with a header Cookie or Authorization. So first
     * check who may see the picture, and then call fetch().
     */
    source?: string | URL | (() => Found | Promise<Found>);
    /** The widths that visitors can choose with ?w=…: they get the next larger one. */
    widths?: readonly number[];
    /** Pixels of the screen for each one of the page: a number, or "auto" for what the browser says. */
    dpr?: number | "auto";
    format?: O;
}
export interface KotsubuOptions {
    /** Hears why a visitor got a picture as it was. By default, this goes to console.error(). */
    onError?(error: unknown, request: Request): void;
}
/** The format of a result without the option `format`: WebP, or without its writer the first of AVIF, JPEG and PNG */
export type DefaultFormat<O extends OutputFormat> = Extract<"webp" extends O ? "webp" : "avif" extends O ? "avif" : "jpeg" extends O ? "jpeg" : "png", O>;
/** `O`: the formats that it can write */
export interface Kotsubu<O extends OutputFormat = OutputFormat> {
    /** Answers a request with a picture. */
    fetch(request: Request, options?: FetchOptions<O>): Promise<Response>;
    /** The function with this name, where the provider has time for it. It encodes as the smallest of the accepted formats that have a writer. */
    convert<const A extends Accept = undefined>(input: ImageInput, options: AutoOptions<A>): Promise<EncodedImage<AcceptedFormat<A, O, DefaultFormat<O>>>>;
    /** Encode the requested format even when it increases the file size. */
    convert<F extends O>(input: ImageInput, options: ConvertOptions<F> & { format: F }): Promise<EncodedImage<F>>;
    convert(input: ImageInput, options?: ConvertOptions<DefaultFormat<O>>): Promise<EncodedImage<DefaultFormat<O>>>;
    /** Pick the smallest acceptable representation. */
    optimize(input: ImageInput, options?: Omit<OptimizeOptions, "format"> & { format?: O | "svg" } | AutoOptions): Promise<OptimizedImage>;
    /** Inspect source and fitted dimensions. This needs a writer, too: the one for WebP, for an animation. */
    metadata(input: ImageInput, options?: ResizeOptions): Promise<ImageMetadata>;
    /** What a page can show until the picture is there. This needs the writer for WebP. */
    placeholder(input: ImageInput, options?: PlaceholderOptions): Promise<Placeholder>;
    /** Convert a few pictures, so that later calls find compiled code. Only without a provider, because with one, the work happens somewhere else. */
    warmUp(options?: WarmUpOptions<O>): Promise<void>;
    /** Does a job right here, for a provider whose work happens somewhere else. */
    run(job: Job): Promise<Result>;
}
/** `new Kotsubu(cloudflare())` or `new Kotsubu(node())`. Without a provider, everything happens right here. */
export const Kotsubu: new (provider?: Provider, options?: KotsubuOptions) => Kotsubu;
