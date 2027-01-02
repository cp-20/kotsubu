import type { ImageFormat, OutputFormat } from "./formats.mjs";

/** The default export of kotsubu/read/jpeg and so on */
export interface Reader<F extends ImageFormat = ImageFormat> {
    readonly reads: F;
}
/** The default export of kotsubu/write/webp and so on */
export interface Writer<F extends OutputFormat = OutputFormat> {
    readonly writes: F | readonly F[];
}
