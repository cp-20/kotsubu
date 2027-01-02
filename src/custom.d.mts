import type { Accept, AcceptedFormat, AutoOptions, ConvertOptions, EncodedImage, ImageFormat, ImageInput, ImageMetadata, Kotsubu as Full, KotsubuOptions, OptimizedImage, OptimizeOptions, OutputFormat, Placeholder, PlaceholderOptions, Provider, ResizeOptions, WarmUpOptions } from "./index.mjs";
import type { Reader, Writer } from "./parts/part.mjs";

export type { Reader, Writer };
export { accepted, KotsubuError, MAX_INPUT_BYTES } from "./index.mjs";
export type { Accept, AcceptedFormat, AutoFormat, AutoOptions, ContentType, DefaultFormat, Dimensions, ErrorCode, FetchOptions, Job, KotsubuOptions, Original, Provider, Result, Results } from "./index.mjs";
export type { ConvertOptions, EncodedImage, ImageFormat, ImageInput, ImageMetadata, OptimizedImage, OptimizeOptions, OutputFormat, Placeholder, PlaceholderOptions, ResizeOptions, WarmUpOptions };

type Written<P> = P extends Writer<infer F> ? F : never;

/** `O`: the formats that it can write */
export interface Kotsubu<O extends OutputFormat = OutputFormat> extends Full<O> {
    /** Convert a few pictures in the global scope of a Worker, so that later calls find compiled code: `await images.warmUp();` */
    warmUp(options?: WarmUpOptions<O>): Promise<void>;
}
/** `formats` are the default exports of kotsubu/read/… and kotsubu/write/…. */
export interface CustomOptions<P extends readonly (Reader | Writer)[]> extends KotsubuOptions {
    formats: P;
}
/**
 * Only what a Worker imports adds to its size, so choose the formats that you need. BMP files can always be read. With a provider, call this at the top level of the main
 * module, so that whoever does the work finds the same formats.
 *
 * ```js
 * import { Kotsubu } from "kotsubu/custom";
 * import jpeg from "kotsubu/read/jpeg";
 * import png from "kotsubu/read/png";
 * import webp from "kotsubu/write/webp";
 *
 * const images = new Kotsubu({ formats: [jpeg, png, webp] });
 * ```
 */
export const Kotsubu: {
    new <const P extends readonly (Reader | Writer)[]>(options: CustomOptions<P>): Kotsubu<Written<P[number]>>;
    new <const P extends readonly (Reader | Writer)[]>(provider: Provider, options: CustomOptions<P>): Kotsubu<Written<P[number]>>;
};
