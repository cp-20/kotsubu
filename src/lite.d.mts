import type * as Full from "./index.mjs";

export { KotsubuError, MAX_INPUT_BYTES } from "./index.mjs";
export type { ContentType, Dimensions, ErrorCode, ImageInput, ResizeOptions } from "./index.mjs";
export type ImageFormat = "png" | "jpeg" | "webp" | "gif" | "tiff";
export type OutputFormat = Exclude<Full.OutputFormat, "avif">;
export type ConvertOptions<F extends OutputFormat = OutputFormat> = Full.ConvertOptions<F>;
export type OptimizeOptions = ConvertOptions;
export type ImageMetadata = Full.ImageMetadata<ImageFormat>;
export type EncodedImage<F extends OutputFormat = OutputFormat> = Full.EncodedImage<F>;
export type OriginalImage = Full.OriginalImage<ImageFormat>;
export type OptimizedImage = EncodedImage | OriginalImage;

/** Encode the requested format even when it increases the file size. */
export function convert<F extends OutputFormat>(
    input: Full.ImageInput, options: ConvertOptions<F> & { format: F }
): Promise<EncodedImage<F>>;
export function convert(
    input: Full.ImageInput, options?: ConvertOptions<"webp">
): Promise<EncodedImage<"webp">>;
export function convert(input: Full.ImageInput, options?: ConvertOptions): Promise<EncodedImage>;
/** Keep the original if the conversion would grow the file. */
export function optimize(input: Full.ImageInput, options?: OptimizeOptions): Promise<OptimizedImage>;
/** Inspect source and fitted dimensions. This can require a full decode and encode. */
export function metadata(input: Full.ImageInput, options?: Full.ResizeOptions): Promise<ImageMetadata>;
