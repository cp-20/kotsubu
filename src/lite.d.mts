import type * as Full from "./index.mjs";

export { accepted, KotsubuError, MAX_INPUT_BYTES } from "./index.mjs";
export type { FetchOptions, Job, KotsubuOptions, Original, Provider, Result, Results } from "./index.mjs";
export type { Accept, AutoFormat, AcceptOptions, ContentType, Dimensions, ErrorCode, ImageInput, Placeholder, PlaceholderOptions, ResizeOptions } from "./index.mjs";
export type ImageFormat = Exclude<Full.ImageFormat, "avif">;
export type OutputFormat = Exclude<Full.OutputFormat, "avif">;
export type ConvertOptions<F extends OutputFormat = OutputFormat> = Full.ConvertOptions<F>;
export interface OptimizeOptions extends Omit<ConvertOptions, "format"> {
    /** Use "svg" to consider only vector output for an SVG source. */
    format?: OutputFormat | "svg";
}
export type ImageMetadata = Full.ImageMetadata<ImageFormat>;
export type EncodedImage<F extends OutputFormat = OutputFormat> = Full.EncodedImage<F>;
export type OriginalImage = Full.OriginalImage<ImageFormat>;
export type RepackedImage = Full.RepackedImage;
export type CompactSvg = Full.CompactSvg;
/** `new Kotsubu(cloudflare())` or `new Kotsubu(node())`, with the formats of this entry */
export type Kotsubu = Full.Kotsubu<OutputFormat>;
export const Kotsubu: new (provider?: Full.Provider, options?: Full.KotsubuOptions) => Kotsubu;
export type OptimizedImage = EncodedImage | OriginalImage | RepackedImage | CompactSvg;

/** Encode as the smallest of the accepted formats. There is no AVIF here. */
export function convert<const A extends Full.Accept = undefined>(
    input: Full.ImageInput, options: Full.AcceptOptions<A>
): Promise<EncodedImage<Full.AcceptedFormat<A, OutputFormat>>>;
/** Encode the requested format even when it increases the file size. */
export function convert<F extends OutputFormat>(
    input: Full.ImageInput, options: ConvertOptions<F> & { format: F }
): Promise<EncodedImage<F>>;
export function convert(
    input: Full.ImageInput, options?: ConvertOptions<"webp">
): Promise<EncodedImage<"webp">>;
export function convert(input: Full.ImageInput, options?: ConvertOptions): Promise<EncodedImage>;
/** Keep the smallest acceptable file. An SVG that needs cleaning can grow. */
export function optimize(input: Full.ImageInput, options?: OptimizeOptions | Full.AcceptOptions): Promise<OptimizedImage>;
/** Inspect source and fitted dimensions. This can require a full decode and encode. */
export function metadata(input: Full.ImageInput, options?: Full.ResizeOptions): Promise<ImageMetadata>;
/** What a page can show until the picture is there: a tiny blurred picture that fits into the HTML, and the average color. */
export function placeholder(input: Full.ImageInput, options?: Full.PlaceholderOptions): Promise<Full.Placeholder>;
/**
 * Convert a few pictures so that later calls find compiled code.
 * Call it once in the global scope of a Worker, where the time does not
 * count towards the CPU limit of a request: `await warmUp();`
 * It covers JPEG, PNG, WebP, GIF and SVG input with WebP output.
 */
export function warmUp(options?: Full.WarmUpOptions<OutputFormat>): Promise<void>;
