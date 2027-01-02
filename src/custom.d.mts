import type { Accept, AcceptedFormat, AutoOptions, ConvertOptions, EncodedImage, ImageFormat, ImageInput, ImageMetadata, OptimizedImage, OptimizeOptions, OutputFormat, Placeholder, PlaceholderOptions, ResizeOptions, WarmUpOptions } from "./index.mjs";

export { accepted, KotsubuError, MAX_INPUT_BYTES } from "./index.mjs";
export type { Accept, AcceptedFormat, AutoFormat, AutoOptions, ContentType, Dimensions, ErrorCode } from "./index.mjs";
export type { ConvertOptions, EncodedImage, ImageFormat, ImageInput, ImageMetadata, OptimizedImage, OptimizeOptions, OutputFormat, Placeholder, PlaceholderOptions, ResizeOptions, WarmUpOptions };

/** The default export of kotsubu/read/jpeg and so on */
export interface Reader<F extends ImageFormat = ImageFormat> {
    readonly reads: F;
}
/** The default export of kotsubu/write/webp and so on */
export interface Writer<F extends OutputFormat = OutputFormat> {
    readonly writes: F | readonly F[];
}
type Written<P> = P extends Writer<infer F> ? F : never;

/** The format of a result without the option `format`: WebP, or without its writer the first of AVIF, JPEG and PNG */
export type DefaultFormat<O extends OutputFormat> = Extract<"webp" extends O ? "webp" : "avif" extends O ? "avif" : "jpeg" extends O ? "jpeg" : "png", O>;

/** The functions of kotsubu for some formats */
export interface Kotsubu<O extends OutputFormat = OutputFormat> {
    /** Encode as the smallest of the accepted formats that have a writer. */
    convert<const A extends Accept = undefined>(input: ImageInput, options: AutoOptions<A>): Promise<EncodedImage<AcceptedFormat<A, O, DefaultFormat<O>>>>;
    /** Encode the requested format even when it increases the file size. */
    convert<F extends O>(input: ImageInput, options: ConvertOptions<F> & { format: F }): Promise<EncodedImage<F>>;
    convert(input: ImageInput, options?: ConvertOptions<DefaultFormat<O>>): Promise<EncodedImage<DefaultFormat<O>>>;
    /** Pick the smallest acceptable representation. */
    optimize(input: ImageInput, options?: Omit<OptimizeOptions, "format"> & { format?: O | "svg" } | AutoOptions): Promise<OptimizedImage>;
    /** Inspect source and fitted dimensions. This needs a writer, too: the one for WebP, for an animation. */
    metadata(input: ImageInput, options?: ResizeOptions): Promise<ImageMetadata>;
    /** Convert a few pictures so that later calls find compiled code. Call it once in the global scope of a Worker. */
    warmUp(options?: WarmUpOptions<O>): Promise<void>;
}

/**
 * Only what a Worker imports adds to its size, so choose the formats that you need. BMP files can always be read.
 *
 * ```js
 * import { createKotsubu } from "kotsubu/custom";
 * import jpeg from "kotsubu/read/jpeg";
 * import png from "kotsubu/read/png";
 * import webp from "kotsubu/write/webp";
 *
 * const { convert } = createKotsubu([jpeg, png, webp]);
 * ```
 */
export function createKotsubu<const P extends readonly (Reader | Writer)[]>(parts: P): Kotsubu<Written<P[number]>>;

/**
 * The function `placeholder()` with the formats of `kotsubu`, which needs the writer for WebP: what a page can show until the picture is there, a tiny blurred
 * picture that fits into the HTML, and the average color.
 */
export function createPlaceholder(kotsubu: Pick<Kotsubu<"webp">, "convert">): (input: ImageInput, options?: PlaceholderOptions) => Promise<Placeholder>;
