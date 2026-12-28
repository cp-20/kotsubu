/** Keep the input unchanged until the promise settles. Streams must be unlocked and bytes must not be shared memory. */
export type ImageInput = Uint8Array | ArrayBuffer | ReadableStream<Uint8Array>;

export type ImageFormat = "png" | "jpeg" | "webp" | "gif" | "tiff" | "svg" | "bmp" | "avif" | "heic";
export type OutputFormat = "webp" | "png" | "jpeg" | "baseline-jpeg" | "avif";
export type ContentType<F extends ImageFormat> = F extends "svg" ? "image/svg+xml" : `image/${F}`;
export interface ResizeOptions {
    /** Fit inside this width. Raster images never grow. Integer from 1 to 8192. */
    width?: number;
    /** Fit inside this height. Raster images never grow. Integer from 1 to 8192. */
    height?: number;
}

export interface ConvertOptions<F extends OutputFormat = OutputFormat> extends ResizeOptions {
    /** Defaults to WebP. */
    format?: F;
    /** 1–100, default 90. WebP at 100 uses lossless encoding, and below that also if it takes about as few bytes. PNG ignores quality. */
    quality?: number;
    /** Time against bytes, for about the same look. "fast" also takes a shorter filter to make pictures smaller, and fewer samples from some JPEG photos. It writes drawings as lossless WebP in about 8 % less time, with 2 % more bytes. "small" makes large drawings about 4 % smaller, and animations without losses 2 to 12 %, but these take up to 2.5 times as long. Default "balanced". */
    effort?: "fast" | "balanced" | "small";
    /** Thin colored lines and edges against time and bytes. Default "auto": this follows from the format and the quality. */
    colors?: "auto" | "simple" | "fine";
    /**
     * For WebP. true: exactly the same pixels. false: a still picture never becomes a lossless file.
     * Frames of an animation can still be lossless if that makes them smaller. Default "auto": the smaller kind, and exact pixels at quality 100.
     * PNG also takes true, because it never has losses. All other combinations are INVALID_OPTIONS.
     */
    lossless?: "auto" | boolean;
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

export interface CompactSvg extends ImageBytes<"svg"> {
    action: "svg";
}
export type OptimizedImage = EncodedImage | OriginalImage | CompactSvg;

export interface ImageMetadata<F extends ImageFormat = ImageFormat> extends Dimensions {
    format: F;
    contentType: ContentType<F>;
    byteLength: number;
    originalWidth: number;
    originalHeight: number;
}

export type ErrorCode =
    | "INVALID_INPUT" | "INVALID_OPTIONS" | "LIMIT_EXCEEDED" | "UNSUPPORTED_FORMAT"
    | "UNSUPPORTED_CONVERSION" | "DECODE_FAILED" | "CODEC_ERROR";
export class KotsubuError extends Error {
    readonly code: ErrorCode;
    constructor(code: ErrorCode, message: string, options?: ErrorOptions);
}
export const MAX_INPUT_BYTES: 8388608;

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
 * An SVG that needs cleaning can grow.
 */
export function optimize(input: ImageInput, options?: OptimizeOptions): Promise<OptimizedImage>;
/** Inspect source and fitted dimensions. This reads the whole file. */
export function metadata(input: ImageInput, options?: ResizeOptions): Promise<ImageMetadata>;
/**
 * Convert a few pictures so that later calls find compiled code.
 * Call it once in the global scope of a Worker, where the time does not
 * count towards the CPU limit of a request: `await warmUp();`
 * It covers JPEG, PNG, WebP, GIF and SVG input with WebP output.
 */
export function warmUp(): Promise<void>;
