import type * as Full from "./index.mjs";
import type { ConvertOptions, EncodedImage, ImageFormat, ImageInput, ImageMetadata, OptimizedImage, OptimizeOptions, OutputFormat, ResizeOptions } from "./index.mjs";

export { KotsubuError, MAX_INPUT_BYTES } from "./index.mjs";
export type { ContentType, Dimensions, ErrorCode } from "./index.mjs";
export type { ConvertOptions, EncodedImage, ImageFormat, ImageInput, ImageMetadata, OptimizedImage, OptimizeOptions, OutputFormat, ResizeOptions };

/** The default export of kotsubu/read/jpeg and so on */
export interface Reader<F extends ImageFormat = ImageFormat> {
    readonly reads: F;
}
/** The default export of kotsubu/write/webp and so on */
export interface Writer<F extends OutputFormat = OutputFormat> {
    readonly writes: F | readonly F[];
}
type Written<P> = P extends Writer<infer F> ? F : never;

interface Convert<O extends OutputFormat> {
    /** Encode the requested format even when it increases the file size. */
    <F extends O>(input: ImageInput, options: ConvertOptions<F> & { format: F }): Promise<EncodedImage<F>>;
}
interface ConvertToWebp {
    (input: ImageInput, options?: ConvertOptions<"webp">): Promise<EncodedImage<"webp">>;
}
interface Optimize<O extends OutputFormat> {
    /** Pick the smallest acceptable representation. */
    (input: ImageInput, options: Omit<OptimizeOptions, "format"> & { format: O | "svg" }): Promise<OptimizedImage>;
}
interface OptimizeToWebp {
    (input: ImageInput, options?: Omit<OptimizeOptions, "format">): Promise<OptimizedImage>;
}

/** The functions of kotsubu for some formats. The default output is WebP, so without its writer, every call needs a format. */
export interface Kotsubu<O extends OutputFormat = OutputFormat> {
    convert: Convert<O> & ("webp" extends O ? ConvertToWebp : unknown);
    optimize: Optimize<O> & ("webp" extends O ? OptimizeToWebp : unknown);
    /** Inspect source and fitted dimensions. This needs a writer, too: the one for WebP, for an animation. */
    metadata(input: ImageInput, options?: ResizeOptions): Promise<ImageMetadata>;
    /** Convert a few pictures so that later calls find compiled code. Call it once in the global scope of a Worker. */
    warmUp: typeof Full.warmUp;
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
