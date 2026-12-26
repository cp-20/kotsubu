import type * as Full from "./index.mjs";

export { KotsubuError, MAX_INPUT_BYTES } from "./index.mjs";
export type { ContentType, Dimensions, ErrorCode, ImageInput, ResizeOptions } from "./index.mjs";
export type ImageFormat = Exclude<Full.ImageFormat, "avif" | "heic">;
export type OutputFormat = Exclude<Full.OutputFormat, "avif">;
export type ConvertOptions<F extends OutputFormat = OutputFormat> = Full.ConvertOptions<F>;
export interface OptimizeOptions extends Omit<ConvertOptions, "format"> {
    /** Use "svg" to consider only vector output for an SVG source. */
    format?: OutputFormat | "svg";
}
export type ImageMetadata = Full.ImageMetadata<ImageFormat>;
export type EncodedImage<F extends OutputFormat = OutputFormat> = Full.EncodedImage<F>;
export type OriginalImage = Full.OriginalImage<ImageFormat>;
export type CompactSvg = Full.CompactSvg;
export type OptimizedImage = EncodedImage | OriginalImage | CompactSvg;

/** Encode the requested format even when it increases the file size. */
export function convert<F extends OutputFormat>(
    input: Full.ImageInput, options: ConvertOptions<F> & { format: F }
): Promise<EncodedImage<F>>;
export function convert(
    input: Full.ImageInput, options?: ConvertOptions<"webp">
): Promise<EncodedImage<"webp">>;
export function convert(input: Full.ImageInput, options?: ConvertOptions): Promise<EncodedImage>;
/** Keep the smallest acceptable file. An SVG that needs cleaning can grow. */
export function optimize(input: Full.ImageInput, options?: OptimizeOptions): Promise<OptimizedImage>;
/** Inspect source and fitted dimensions. This can require a full decode and encode. */
export function metadata(input: Full.ImageInput, options?: Full.ResizeOptions): Promise<ImageMetadata>;
/**
 * Convert a few pictures so that later calls find compiled code.
 * Call it once in the global scope of a Worker, where the time does not
 * count towards the CPU limit of a request: `await warmUp();`
 * It covers JPEG, PNG, WebP, GIF and SVG input with WebP output.
 */
export function warmUp(): Promise<void>;
